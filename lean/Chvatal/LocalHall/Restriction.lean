import Chvatal.LocalHall.ShortQuota

/-!
# Restricting the quota problem to a vertex subset

The target set remains intact. Independent sets, degrees, sparse sets
and tests can therefore be compared directly in the original graph.
The forest obtained on the subset is returned with isolated vertices
outside that subset.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Finset Rotations Strands
open scoped Classical

variable {V Y : Type*} {D A : Set V} {H F : SimpleGraph V} {f t M u : ℕ} {β γ : ℝ}

theorem map_acyclic {G : SimpleGraph Y} (e : Y ↪ V)
    (h : G.IsAcyclic) : (G.map e).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y he
  obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj e G x y).mp he
  apply isBridge_iff.mpr
  intro hh
  have lift (z : V) (hr : (cut (G.map e) (e a) (e b)).Reachable (e a) z) :
      ∃ c, e c = z ∧ (cut G a b).Reachable a c := by
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact ⟨a,rfl,.rfl⟩
    | tail _ hd ih =>
      obtain ⟨c,rfl,hc⟩ := ih
      obtain ⟨hd,hne⟩ := deleteEdges_adj.mp hd
      obtain ⟨r,s,hrs,he,rfl⟩ := (map_adj e G _ _).mp hd
      obtain rfl := e.injective he
      refine ⟨s,rfl,hc.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hrs,?_⟩))⟩
      intro hx
      exact hne (congrArg (Sym2.map e) (show s(r,s) = s(a,b) from hx))
  obtain ⟨z,hz,hr⟩ := lift (e b) hh
  obtain rfl := e.injective hz
  exact cut_separates h hab hr

theorem map_empty {G : SimpleGraph D} {v : V} (hv : v ∉ D) :
    (G.map (Function.Embedding.subtype D)).neighborSet v = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨a,_,_,rfl,_⟩ := (map_adj (Function.Embedding.subtype D) G _ _).mp hy
  exact hv a.property

theorem map_induced_le {G : SimpleGraph D} (h : G ≤ H.induce D) :
    G.map (Function.Embedding.subtype D) ≤ H := by
  intro x y he
  obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj (Function.Embedding.subtype D) G x y).mp he
  exact h hab

theorem le_map_induced {G : SimpleGraph D} (h : H.induce D ≤ G)
    (hs : ∀ x y, H.Adj x y → x ∈ D) :
    H ≤ G.map (Function.Embedding.subtype D) := by
  intro x y he
  exact (map_adj (Function.Embedding.subtype D) G x y).mpr
    ⟨⟨x,hs _ _ he⟩,⟨y,hs _ _ he.symm⟩,h he,rfl,rfl⟩

def target (D A : Set V) := {v : D | v.val ∈ A}

section

variable [Finite V]

theorem restrict_expansion (he : Expands H A t) (ha : A ⊆ D) :
    Expands (H.induce D) (target D A) t := by
  intro I hi
  let e : D → V := Subtype.val
  have hh : H.IsIndepSet (e '' I) := by
    apply H.isIndepSet_iff.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy e'
    exact (H.induce D).isIndepSet_iff.mp hi hx hy (fun h => hxy (congrArg e h)) e'
  have hc : A ∩ neighbors H (e '' I) ⊆ e '' (target D A ∩ neighbors (H.induce D) I) := by
    rintro y ⟨hy, _, ⟨x,hx,rfl⟩, hxy⟩
    exact ⟨⟨y,ha hy⟩,⟨hy, x,hx,hxy⟩,rfl⟩
  have hd := (he _ hh).trans ((Set.ncard_le_ncard hc).trans Set.ncard_image_le)
  rwa [Set.ncard_image_of_injective I (show Function.Injective e from Subtype.val_injective)] at hd

theorem restrict_degree (x : D) :
    ((H.induce D).neighborSet x).ncard ≤ (H.neighborSet x.val).ncard :=
  Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hx => hx) Subtype.val_injective.injOn

theorem restrict_lower (ha : A ⊆ D) (x : D) :
    (A ∩ F.neighborSet x.val).ncard ≤
    (target D A ∩ (F.induce D).neighborSet x).ncard := by
  have hc : A ∩ F.neighborSet x.val ⊆
      Subtype.val '' (target D A ∩ (F.induce D).neighborSet x) := by
    rintro y ⟨hy,hxy⟩
    exact ⟨⟨y,ha hy⟩,⟨hy,hxy⟩,rfl⟩
  exact (Set.ncard_le_ncard hc).trans Set.ncard_image_le

theorem restrict_sparse (hs : ∀ X : Finset V, X.card ≤ M →
    ((F.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card)
    (X : Finset D) (hx : X.card ≤ M) :
    (((F.induce D).induce (↑X : Set D)).edgeSet.ncard : ℝ) ≤ γ * f * X.card := by
  let S := X.image Subtype.val
  have he : S.card = X.card := card_image_of_injective _ Subtype.val_injective
  let φ : (F.induce D).induce (↑X : Set D) →g F.induce (↑S : Set V) := {
    toFun := fun x => ⟨x.val.val, mem_image_of_mem _ x.property⟩
    map_rel' := fun {_ _} a => a }
  have hi : Function.Injective φ := fun _ _ h => Subtype.ext
    (Subtype.ext (congrArg (fun z : (↑S : Set V) => z.val) h))
  have hd := Nat.card_le_card_of_injective _ (Hom.mapEdgeSet.injective φ hi)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hd
  refine (Nat.cast_le.mpr hd).trans ?_
  have hh := hs S (he.trans_le hx)
  rwa [he] at hh

def test (D : Set V) (X : Finset V) := (target D (↑X : Set V)).toFinite.toFinset

@[simp] theorem test_mem (v : D) (X : Finset V) : v ∈ test D X ↔ v.val ∈ X :=
  Set.Finite.mem_toFinset _

theorem test_size (D : Set V) (X : Finset V) : (test D X).card ≤ X.card :=
  card_le_card_of_injOn Subtype.val (fun _ h => (test_mem _ _).mp h) Subtype.val_injective.injOn

end

variable [Fintype V]

theorem test_count (S : V → Finset V) (h : ∀ v, {x | v ∈ S x}.ncard ≤ u) (v : D) :
    #{X ∈ univ.image (fun i => test D (S i)) | v ∈ X} ≤ u := by
  have hc : (↑(univ.image (fun i => test D (S i)) |>.filter fun X => v ∈ X) :
      Set (Finset D)) ⊆ (fun i => test D (S i)) '' {x | v.val ∈ S x} := by
    intro X hX
    obtain ⟨hX,hv⟩ := mem_filter.mp hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    exact ⟨i, (test_mem _ _).mp hv, rfl⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hc).trans (le_trans Set.ncard_image_le (h _))

end Chvatal.LocalHall
