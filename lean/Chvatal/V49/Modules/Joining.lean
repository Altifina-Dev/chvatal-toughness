import Chvatal.Modules

/-!
# Avoiding both ends of a prescribed edge

Keep two vertices out of all the joining routes. Removing them from
the set allowed for interiors costs at most one unit of toughness
and at most two neighbors in each factor list. The budget for the
simultaneous joins allows for these losses.
-/

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample Modules.Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {H : ℕ → ℕ} {l n t f : ℕ} {r : Plan.{u}} {L : Layout G H l r}

lemma tough_sdiff {U D : Finset V} (hd : D.card ≤ 2) {s : ℕ}
    (ht : s + 1 ≤ t) (h : Tough (G.induce (↑U : Set V)) t) :
    Tough (G.induce (↑(U \ D) : Set V)) s := by
  intro S hs
  let A := (↑U : Set V)
  let B := (↑(U \ D) : Set V)
  let e : B ↪ A := ⟨fun x ↦ ⟨x.val,(mem_sdiff.mp x.property).1⟩,
    fun _ _ he ↦ Subtype.ext (congrArg (fun z : A ↦ z.val) he)⟩
  let T := {x : A | x.val ∈ D} ∪ (e '' S)
  have hc : T.ncard ≤ 2 + S.ncard := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ Set.ncard_image_le)
    rw [← Set.ncard_coe_finset] at hd
    exact (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hx ↦ hx)
      Subtype.val_injective.injOn).trans hd
  let a (x : ↥(Tᶜ : Set A)) : B :=
    ⟨x.val.val,mem_sdiff.mpr ⟨x.val.property,fun hh ↦ x.property (.inl hh)⟩⟩
  let φ : (G.induce A).induce Tᶜ →g (G.induce B).induce Sᶜ :=
    ⟨fun x ↦ ⟨a x,fun hh ↦ x.property (.inr ⟨a x,hh,rfl⟩)⟩,fun h ↦ h⟩
  have sur : Function.Surjective (ConnectedComponent.map φ) := by
    intro z
    obtain ⟨y,rfl⟩ := z.exists_rep
    have hh : e y.val ∉ T := by
      rintro (hd|⟨u,hu,hu'⟩)
      · exact (mem_sdiff.mp y.val.property).2 hd
      · exact y.property (e.injective hu' ▸ hu)
    exact ⟨((G.induce A).induce Tᶜ).connectedComponentMk ⟨e y.val,hh⟩,rfl⟩
  have hle := Nat.card_le_card_of_surjective _ sur
  have hm := (Nat.mul_le_mul ht hle).trans (h T (hs.trans hle))
  rw [Nat.add_mul,one_mul] at hm
  have hx := hm.trans hc
  change 2 ≤ Nat.card ((G.induce B).induce Sᶜ).ConnectedComponent at hs
  change s * Nat.card ((G.induce B).induce Sᶜ).ConnectedComponent ≤ _
  omega

omit [Fintype V] in
lemma short_mono {P U D : Finset V} {p : Route V} (h : Join.Short G P (U \ D) p) :
    Join.Short G P U p := by
  have hm : (U \ D) \ P ⊆ U \ P := sdiff_subset_sdiff sdiff_subset (Subset.refl _)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rcases h.2.2.2 with he|⟨x,hx,he⟩|⟨x,hx,y,hy,he⟩
  · exact .inl he
  · exact .inr (.inl ⟨x,hm hx,he⟩)
  · exact .inr (.inr ⟨x,hm hx,y,hm hy,he⟩)

structure Budget (n t : ℕ) : Prop where
  pos : 1 ≤ t
  cost : 4 * (412:ℝ) * ((2 + 1 / (base n / 4)) / t +
    (1 + 1 / (1 / 400)) / ((n:ℝ) + 1)) ≤ 1

lemma budget_exists : ∃ n t : ℕ, Budget n t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8 * (412:ℝ) * (1 + 1 / (1 / 400)))
  obtain ⟨t,ht⟩ := exists_nat_gt (8 * (412:ℝ) * (2 + 1 / (base n / 4)))
  have hb := base_pos n
  have ht' : (0:ℝ) < t := lt_trans (by positivity) ht
  have hc : 4 * (412:ℝ) * ((2 + 1 / (base n / 4)) / t) ≤ 1 / 2 := by
    rw [← mul_div_assoc,div_le_iff₀ ht']
    linarith only [ht]
  have hc' : 4 * (412:ℝ) * ((1 + 1 / (1 / 400)) / ((n:ℝ) + 1)) ≤ 1 / 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hn]
  exact ⟨n,t,by exact_mod_cast ht',by rw [mul_add]; linarith only [hc,hc']⟩

def Budget.join (h : Budget n t) (hf : 0 < f) : Join.Parameters where
  f := f
  j := 412
  m := n+1
  D := 0
  t := t
  μ := base n / 4
  lam := 1/400
  hf := hf
  hj := by decide
  hm := Nat.succ_pos _
  ht := by exact_mod_cast (show 0 < t from h.pos)
  hμ := div_pos (base_pos _) (by norm_num)
  hlam := by norm_num
  cost := by simpa using h.cost

theorem tree_constants :
    ∃ n t s ℓ : ℕ, Budget n t ∧ 1 ≤ (s:ℝ) * (base n / 8000) ∧
      Palette.{u,0} (base n) (mass n) ℓ := by
  obtain ⟨n,t,h⟩ := budget_exists
  have hp := base_pos n
  obtain ⟨s,hs⟩ := exists_nat_gt (1 / (base n / 8000))
  rw [div_lt_iff₀ (by positivity)] at hs
  obtain ⟨ℓ,hℓ⟩ := Probabilities.palette.{u,0} (masses n)
    ((base_le n).trans (by norm_num))
  exact ⟨n,t,s,ℓ,h,hs.le,hℓ⟩

variable {Y : TreeColor n → Finset L.EVertex} {D : Finset L.EVertex}
    (h : L.Classes (mass n) Y (.inr false)) (ha : Budget n t)
    (ht : t + 1 ≤ r.Q') (hf : 800 ≤ r.f) (hd : D.card ≤ 2)

include h ht hf hd in
lemma input [Nonempty V] (c : TreeColor n)
    {P : Finset L.EVertex} {b : L.EVertex → L.EVertex}
    (hl : Large P (n+1) b) (hs : Y c ⊆ P) (hu : P ⊆ L.free) :
    Join.Input (ha.join r.factor_positive) (G.induce (↑L.E : Set V))
      L.localFactor P (L.selected \ D) b := by
  have hpos := r.factor_positive
  have hb : ∀ x, base n / 4 * r.f ≤ ((offers L.localFactor P x).card : ℝ) := by
    intro x
    have hh := (h.factor c x).1
    have hi : ((offers L.localFactor (Y c) x).card : ℝ) ≤ (offers L.localFactor P x).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))
    linarith only [hh,hi,mul_le_mul_of_nonneg_right ((masses n).lower c)
      (Nat.cast_nonneg r.f)]
  refine ⟨L.outside.sub,fun x ↦ (L.outside.regular x).le,hl,?_,?_,fun x _ ↦ hb x,?_,?_⟩
  · let v := Classical.arbitrary V
    have hc : 0 < (offers L.factor ((Y c).image (inclusion L.E)) v).card := by
      have hh := (masses n).pos.trans_le ((masses n).lower c)
      exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < mass n c * r.f / 8000) (h.host c v))
    obtain ⟨_,hx⟩ := card_pos.mp hc
    obtain ⟨x,hx,_⟩ := mem_image.mp (mem_filter.mp hx).1
    exact ⟨x,hs hx⟩
  · exact Or.inr (disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (hu hx)).2 ∘ fun h ↦ (mem_sdiff.mp h).1)
  · intro x _
    have hsub : offers L.localFactor L.selected x ⊆ offers L.localFactor (L.selected \ D) x ∪ D := by
      intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      by_cases h : v ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,h⟩,he⟩)
    have hh := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
    change (1/400 : ℝ) * r.f ≤ _
    have hh' : ((offers L.localFactor L.selected x).card : ℝ) ≤
        (offers L.localFactor (L.selected \ D) x).card + 2 := by exact_mod_cast hh
    linarith only [(L.outside.localBounds x).1,hh',show (800:ℝ) ≤ r.f by exact_mod_cast hf]
  · intro S hS
    change (t : ℝ) * _ ≤ _
    exact_mod_cast tough_sdiff hd ht L.outside.tough S hS

include h ht hf hd ha in
lemma joined [Nonempty V] {g : L.EVertex → ↥L.modules}
    (hy : ∀ c, Disjoint (Y c) D) (A : Labels (Y (.inr true)) (n+1) g) :
    ∃ J : L.Joined Y g, ∀ i, ∀ p ∈ J.routes i, Disjoint p.used D := by
  let W (i : Fin 411) := Classical.choice (h.paths i)
  let P : Fin 412 → Finset L.EVertex := Fin.cases (Y (.inr true)) (fun i ↦ (W i).support)
  let b : Fin 412 → L.EVertex → L.EVertex := Fin.cases A.block (fun i ↦ (W i).block)
  have hsub (i : Fin 411) : (W i).support ⊆ L.free := by
    intro x hx
    obtain ⟨⟨y,j⟩,_,rfl⟩ := mem_image.mp hx
    exact h.subset _ ((W i).belongs y j)
  have hi (j : Fin 412) :
      Join.Input (ha.join r.factor_positive) L.onE L.localFactor (P j) (L.selected \ D) (b j) := by
    cases j using Fin.cases with
    | zero => exact input h ha ht hf hd _ A.large (by rfl) (h.subset (.inr true))
    | succ i =>
      simp only [P,b,Fin.cases_succ]
      exact input h ha ht hf hd (.inl (i,0)) (W i).large (W i).start_subset (hsub i)
  have hap (j : Fin 412) : Disjoint (L.selected \ D) (P j) := by
    have hh : P j ⊆ L.free := by
      cases j using Fin.cases with
      | zero => exact h.subset _
      | succ i => simpa [P] using hsub i
    exact disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (hh hy)).2 (mem_sdiff.mp hx).1
  obtain ⟨K,hK,hl⟩ := joint (a := ha.join r.factor_positive)
    (P := P) (b := b) rfl hi hap
  have hfree (j : Fin 412) : Disjoint (P j) D := by
    cases j using Fin.cases with
    | zero => exact hy _
    | succ i =>
      simp only [P,Fin.cases_succ]
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨⟨y,k⟩,_,rfl⟩ := mem_image.mp hx
      exact disjoint_left.mp (hy _) ((W i).belongs y k) hx'
  refine ⟨⟨W,A,K,hK,?_,?_,(hl (0 : Fin 412)).1,fun p hp ↦ short_mono ((hl (0 : Fin 412)).2 p hp)⟩,?_⟩
  · intro i
    simpa only [P,b,Fin.cases_succ] using (hl i.succ).1
  · intro i p hp
    simpa only [P,Fin.cases_succ] using short_mono ((hl i.succ).2 p hp)
  · intro i p hp
    have hh := (hl i).2 p hp
    refine disjoint_left.mpr ?_
    intro x hx hx'
    rcases mem_insert.mp hx with rfl|hx
    · exact disjoint_left.mp (hfree i) hh.1 hx'
    rcases mem_insert.mp hx with rfl|hx
    · exact disjoint_left.mp (hfree i) hh.2.1 hx'
    exact (mem_sdiff.mp (mem_sdiff.mp (hh.inside.1 hx)).1).2 hx'

open Modules.Layout

def Fresh [Nonempty ↥L.modules] {S : Finset V} (A : L.Prepared Y S) (x : V) :=
  x ∈ L.E ∧ x ∉ L.insideSet Y ∪ S ∧ ∀ i, x ∉ A.placed i

variable {C : Type*} [Fintype C] {p : C → ℝ} {a : ℝ} {R s : ℕ}
    {Z : C → Finset V} {b c d : C}

lemma prepare [Nonempty V] [Nonempty ↥L.modules]
    (hz : L.Shades p Z R) (hp : Probabilities p a)
    (hb : p b = 1/8) (hc : p c = 1/8) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hy : L.Classes (mass n) Y (.inr false))
    (ha : Budget n t) (ht' : t + 1 ≤ r.Q') (hf' : 800 ≤ r.f)
    (M : Finset L.EVertex) (hm : M.card ≤ 2) (hy' : ∀ i, Disjoint (Y i) M)
    (hs : 1 ≤ (s:ℝ) * (base n / 8000))
    (hf : (((n+1)*s : ℕ) : ℝ) ≤ p d * r.f / 4) :
    ∃ B : L.Prepared Y (L.protectedSet (Z b) (Z c) (Z d)), ∀ x ∈ M, Fresh B x.val := by
  let S := L.protectedSet (Z b) (Z c) (Z d)
  let T := L.targets Y (Z b) (Z c)
  obtain ⟨A⟩ := representatives hy hz hp d hs hf
  have hd := L.available_disjoint (hz.1.1 d)
  have ht : Disjoint T (Z d) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hd.1.symm.mono_left (L.inside_E Y),hz.1.2.1 hbd⟩,
      disjoint_union_left.mpr ⟨hd.2.symm.mono_left L.safe_removed,hz.1.2.1 hcd⟩⟩
  have he : T ∪ Z d = L.insideSet Y ∪ S := by
    simp [T,S,targets,protectedSet,union_assoc]
  have hC : ∃ K : ShortTrees.Children G (L.insideSet Y ∪ S) L.noncores 4,
      Nonempty (Labels (Y (.inr true)) (n+1) (label K)) := by
    rw [← he]
    exact use_reps A (hz.five hp hb hc hbc hy) ht
  obtain ⟨K,⟨D⟩⟩ := hC
  obtain ⟨J,hJ⟩ := joined hy ha ht' hf' hm hy' D
  have hout : Disjoint S L.E := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨(L.available_disjoint (hz.1.1 b)).1,disjoint_union_left.mpr
      ⟨L.removed_E.mono_left L.safe_removed,(L.available_disjoint (hz.1.1 c)).1⟩⟩,hd.1⟩
  let B : L.Prepared Y S := ⟨hy,hout,K,J⟩
  refine ⟨B,fun x hx ↦ ⟨x.property,?_,?_⟩⟩
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have hh : y = x := (inclusion L.E).injective he
      exact disjoint_left.mp (hy' _) hy (hh.symm ▸ hx)
    · exact disjoint_left.mp hout h x.property
  · intro i hi
    obtain ⟨y,hy,he⟩ := mem_image.mp hi
    have hh : y = x := (inclusion L.E).injective he
    subst y
    rcases B.classify i _ hy with h|h
    · obtain ⟨c,hc,_⟩ := B.source_color i _ h
      exact disjoint_left.mp (hy' c) hc hx
    · obtain ⟨_,p,hp,hu⟩ := h
      exact disjoint_left.mp (hJ i p hp) hu hx

end

end Chvatal.V49
