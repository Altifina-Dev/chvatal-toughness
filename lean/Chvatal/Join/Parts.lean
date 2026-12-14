import Chvatal.Join.Complete

/-!
# Disjoint families of graphs

A part is the image of an embedding. The graph on its own vertex
type is the pullback along that embedding. This handles both induced
subgraphs and the single-graph case, using the identity embedding.
-/

namespace Chvatal.Join.Sample

open Finset ShortTrees SimpleGraph
open scoped Classical

noncomputable section

universe u w

variable {V X : Type*} {G F : SimpleGraph V} {H : SimpleGraph X} {t R : ℕ}

lemma tough_equiv [Finite V] [Finite X] (e : V ≃ X)
    (h : ∀ x y, G.Adj x y → H.Adj (e x) (e y)) (ht : Tough G t) : Tough H t := by
  intro S hs
  let A := e ⁻¹' S
  let f : G.induce Aᶜ →g H.induce Sᶜ :=
    ⟨fun v ↦ ⟨e v.val, v.property⟩, fun hv ↦ h _ _ hv⟩
  have hf : Function.Surjective (SimpleGraph.ConnectedComponent.map f) := by
    intro z
    obtain ⟨v, rfl⟩ := z.exists_rep
    obtain ⟨x, hx⟩ := e.surjective v.val
    have hh : x ∈ Aᶜ := by
      change e x ∉ S
      rw [hx]
      exact v.property
    refine ⟨(G.induce Aᶜ).connectedComponentMk ⟨x, hh⟩, ?_⟩
    exact congrArg (H.induce Sᶜ).connectedComponentMk (Subtype.ext hx)
  have hc := Nat.card_le_card_of_surjective _ hf
  have hh := ht A (hs.trans hc)
  have he : e '' A = S := Set.image_preimage_eq _ e.surjective
  rw [← Set.ncard_image_of_injective _ e.injective, he] at hh
  exact (Nat.mul_le_mul_left t hc).trans hh

variable [DecidableEq V] [Fintype X]

def scope (e : X ↪ V) := univ.image e
def part (e : X ↪ V) (P : Finset V) := univ.filter (fun x ↦ e x ∈ P)

@[simp] lemma mem_part {e : X ↪ V} {x : X} {P : Finset V} :
    x ∈ part e P ↔ e x ∈ P := by simp [part]

@[simp] lemma mem_scope {e : X ↪ V} {x : V} :
    x ∈ scope e ↔ ∃ z, e z = x := by simp [scope]

lemma in_scope (e : X ↪ V) (x : X) : e x ∈ scope e :=
  mem_scope.mpr ⟨x, rfl⟩

lemma part_image (e : X ↪ V) (P : Finset V) : (part e P).image e = P ∩ scope e := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨mem_part.mp hz, in_scope _ _⟩
  · intro hx
    obtain ⟨hx, hx'⟩ := mem_inter.mp hx
    obtain ⟨z, rfl⟩ := mem_scope.mp hx'
    exact mem_image.mpr ⟨z, mem_part.mpr hx, rfl⟩

lemma part_mono (e : X ↪ V) {P U : Finset V} (h : P ⊆ U) : part e P ⊆ part e U :=
  fun _ hx ↦ mem_part.mpr (h (mem_part.mp hx))

def onPart (e : X ↪ V) (P : Finset V) : ↥(↑(part e P) : Set X) ≃ ↥(↑(P ∩ scope e) : Set V) :=
  let f : ↥(↑(part e P) : Set X) → ↥(↑(P ∩ scope e) : Set V) :=
    fun z ↦ ⟨e z.val, mem_inter.mpr ⟨mem_part.mp z.property, in_scope _ _⟩⟩
  Equiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), by
    intro x
    obtain ⟨hx, hx'⟩ := mem_inter.mp x.property
    obtain ⟨z, hz⟩ := mem_scope.mp hx'
    refine ⟨⟨z, mem_part.mpr (by rw [hz]; exact hx)⟩, Subtype.ext hz⟩⟩

lemma scope_tough [Finite V] (e : X ↪ V) (h : Tough (G.comap e) t) :
    ToughOn G (scope e) t := by
  let f : X → ↥(↑(scope e) : Set V) := fun x ↦ ⟨e x, in_scope _ _⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ hx ↦ e.injective (congrArg Subtype.val hx), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := mem_scope.mp y.property
    exact ⟨x, Subtype.ext hx⟩
  have ht : Tough (G.induce (↑(scope e) : Set V)) t :=
    tough_equiv (Equiv.ofBijective f hf) (fun _ _ h ↦ h) h
  intro Z hZ
  exact_mod_cast ht Z hZ

lemma part_tough [Finite V] (e : X ↪ V) (P : Finset V)
    (h : Tough (G.induce (↑(P ∩ scope e) : Set V)) t) :
    Tough ((G.comap e).induce (↑(part e P) : Set X)) t := by
  let a := onPart e P
  apply tough_equiv a.symm _ h
  intro x y he
  change G.Adj (a (a.symm x)).val (a (a.symm y)).val
  rw [a.apply_symm_apply, a.apply_symm_apply]
  exact he

/-- A disjoint union. Edges between parts are excluded. -/
structure Parts {B : Type*} {Z : B → Type*} [∀ i, Fintype (Z i)]
    (G : SimpleGraph V) (e : ∀ i, Z i ↪ V) : Prop where
  cover : ∀ v, ∃ i, v ∈ scope (e i)
  separate : ∀ i j, i ≠ j → Disjoint (scope (e i)) (scope (e j))
  closed : ∀ i, ∀ x ∈ scope (e i), G.neighborSet x ⊆ (↑(scope (e i)) : Set V)

variable {B : Type*} {Z : B → Type*} [∀ i, Fintype (Z i)] {e : ∀ i, Z i ↪ V}

lemma Parts.nonempty (i : B) (ho : 2 * t + 1 ≤ Nat.card (Z i)) :
    (scope (e i)).Nonempty := by
  obtain ⟨x⟩ : Nonempty (Z i) := Nat.card_pos_iff.mp (by omega) |>.1
  exact ⟨_, in_scope _ x⟩

lemma Parts.degree [Finite V] (h : Parts G e) (hf : F ≤ G) (i : B) (x : Z i) (P : Finset V) :
    ((F.comap (e i)).neighborSet x ∩ (↑(part (e i) P) : Set (Z i))).ncard =
      (F.neighborSet (e i x) ∩ (↑P : Set V)).ncard := by
  rw [← Set.ncard_image_of_injective _ (e i).injective]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨hz, mem_part.mp hz'⟩
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, rfl⟩ := mem_scope.mp (h.closed i _ (in_scope (e i) x) (neighborSet_mono hf _ hy))
    exact ⟨z, ⟨hy, mem_part.mpr hy'⟩, rfl⟩

lemma Parts.degree_all [Fintype V] (h : Parts G e) (hf : F ≤ G) (i : B) (x : Z i) :
    ((F.comap (e i)).neighborSet x).ncard = (F.neighborSet (e i x)).ncard := by
  have he : part (e i) univ = univ := by ext; simp
  simpa [he] using h.degree hf i x univ

lemma Parts.expansion [Fintype B] [Finite V] (h : Parts G e)
    (ht : ∀ i, Tough (G.comap (e i)) t) (ho : ∀ i, 2 * t + 1 ≤ Nat.card (Z i))
    (I : Set V) (hi : G.IsIndepSet I) : t * I.ncard ≤ (neighbors G I).ncard := by
  let J := fun i ↦ (e i) ⁻¹' I
  let A (i : B) := ((e i) '' J i).toFinite.toFinset
  let N (i : B) := ((e i) '' neighbors (G.comap (e i)) (J i)).toFinite.toFinset
  have hh (i : B) : t * (A i).card ≤ (N i).card := by
    have hj : (G.comap (e i)).IsIndepSet (J i) := by
      apply (G.comap (e i)).isIndepSet_iff.mpr
      intro x hx y hy hne he
      exact G.isIndepSet_iff.mp hi hx hy ((e i).injective.ne hne) he
    have ha : (↑(A i) : Set V) = (e i) '' J i := Set.Finite.coe_toFinset _
    have hn : (↑(N i) : Set V) = (e i) '' neighbors (G.comap (e i)) (J i) :=
      Set.Finite.coe_toFinset _
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ha, hn,
      Set.ncard_image_of_injective _ (e i).injective, Set.ncard_image_of_injective _ (e i).injective]
    exact (ht i).independent_expansion (ho i) hj
  have hsub : I ⊆ (↑(univ.biUnion A) : Set V) := by
    intro x hx
    obtain ⟨i, hi⟩ := h.cover x
    obtain ⟨y, rfl⟩ := mem_scope.mp hi
    exact mem_biUnion.mpr ⟨i, mem_univ _, (Set.Finite.mem_toFinset _).mpr ⟨y, hx, rfl⟩⟩
  have h₁ := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h₁
  have hdis : (↑(univ : Finset B) : Set B).PairwiseDisjoint N := by
    intro i _ j _ hn
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y, _, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    obtain ⟨z, _, he⟩ := (Set.Finite.mem_toFinset _).mp hx'
    exact disjoint_left.mp (h.separate i j hn) (in_scope (e i) y) (mem_scope.mpr ⟨z, he⟩)
  have h₂ : (↑(univ.biUnion N) : Set V) ⊆ neighbors G I := by
    intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    obtain ⟨y, ⟨z, hz, he⟩, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact ⟨e i z, hz, he⟩
  refine (Nat.mul_le_mul_left _ (h₁.trans card_biUnion_le)).trans ?_
  apply le_trans _ (Set.ncard_le_ncard h₂)
  rw [Set.ncard_coe_finset, card_biUnion hdis, mul_sum]
  exact sum_le_sum (fun i _ ↦ hh i)

lemma Parts.local_expansion (h : Parts G e) [∀ i, DecidableEq (Z i)] {P : Finset V}
    (hex : Expands G P R) (i : B) : Expands (G.comap (e i)) (part (e i) P) R := by
  intro I hi
  have hj : G.IsIndepSet (↑(I.image (e i)) : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy hn he
    obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy
    exact (G.comap (e i)).isIndepSet_iff.mp hi hx₁ hy₁ (fun h ↦ hn (congrArg (e i) h)) he
  have hh := hex _ hj
  rw [card_image_of_injective _ (e i).injective] at hh
  refine hh.trans ?_
  rw [← card_image_of_injective (I.biUnion _) (e i).injective]
  apply card_le_card
  intro x hx
  obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
  obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy
  obtain ⟨hp, he⟩ := mem_filter.mp hx
  obtain ⟨z, rfl⟩ := mem_scope.mp (h.closed i _ (in_scope (e i) y) he)
  exact mem_image.mpr ⟨z, mem_biUnion.mpr
    ⟨y, hy₁, mem_filter.mpr ⟨mem_part.mpr hp, he⟩⟩, rfl⟩

end

end Chvatal.Join.Sample
