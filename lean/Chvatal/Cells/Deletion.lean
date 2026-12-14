import Chvatal.Cuts.Small

/-!
# Components after deleting edges at designated end marks

All small components left on the marks together have at most as many
vertices as were deleted. A class of cells disjoint from the large
surviving components thus uses only deleted marks and these small
components. Bounding the other classes by the number of large components
gives the deletion estimate with coefficient three.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph Cuts
open scoped Classical

variable {V K : Type*} [Finite V] {G : SimpleGraph V} {f L q : ℕ} {c b : ℝ}

/-- The surviving small components have total order at most |Y|. -/
theorem small_components (hi : LocalIndependence G f L) (hf : 0 < f) (hq : 4 * f ≤ q)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (Y : Set V) :
    (together {C : (G.induce Yᶜ).ConnectedComponent | C.supp.ncard ≤ L}).ncard ≤
      Y.ncard := by
  let H := G.induce Yᶜ
  let T := together {C : H.ConnectedComponent | C.supp.ncard ≤ L}
  let X := Subtype.val '' T
  have hsub : X ⊆ Yᶜ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let incl : G.induce X →g H := ⟨fun x => ⟨x.val, hsub x.property⟩, fun h => h⟩
  have hinj : Function.Injective incl := fun _ _ he =>
    Subtype.ext (congrArg (fun z : ↥(Yᶜ) => z.val) he)
  have hc (D : (G.induce X).ConnectedComponent) : D.supp.ncard ≤ L := by
    obtain ⟨x, rfl⟩ := D.exists_rep
    obtain ⟨y, hy, he⟩ := x.property
    have hh : incl x = y := Subtype.ext he.symm
    have hh' : ((G.induce X).connectedComponentMk x).map incl = H.connectedComponentMk y := by
      rw [← hh]
      rfl
    have hu : ((G.induce X).connectedComponentMk x).supp.ncard ≤
        (H.connectedComponentMk y).supp.ncard := by
      rw [← hh']
      refine Set.ncard_le_ncard_of_injOn incl ?_ hinj.injOn
      intro z hz
      exact congrArg (ConnectedComponent.map incl)
        ((((G.induce X).connectedComponentMk x).mem_supp_iff z).mp hz)
    exact hu.trans (mem_together.mp hy)
  have hn : neighbors G X \ X ⊆ Y := by
    rintro v ⟨⟨w, hw, h⟩, hv⟩
    by_contra hv'
    obtain ⟨x, hx, rfl⟩ := hw
    let y : ↥(Yᶜ) := ⟨v, hv'⟩
    have ha : H.Adj x y := h
    have hm : y ∈ (H.connectedComponentMk x).supp :=
      ((H.connectedComponentMk x).mem_supp_congr_adj ha).mp rfl
    have he := ((H.connectedComponentMk x).mem_supp_iff y).mp hm
    exact hv ⟨y, mem_together.mpr (he.symm ▸ mem_together.mp hx), rfl⟩
  have hh := local_expansion hi hex X hc
  have hh' := (Nat.mul_le_mul_right X.ncard hq).trans hh
  have ht := Set.ncard_le_ncard hn
  have hle : X.ncard ≤ Y.ncard := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * f by omega)
    rw [Nat.mul_add] at hh'
    have hh'' := Nat.mul_le_mul_left (2 * f) ht
    linarith
  rwa [show X.ncard = T.ncard from Set.ncard_image_of_injective _ Subtype.val_injective] at hle

theorem large_components (hp : Power G (1 / 4) c) (hc : 0 < c) (hb : 0 < b)
    (hbc : b * c ≤ (L : ℝ) ^ (1 / 4 : ℝ)) (Y : Set V) :
    (({C : (G.induce Yᶜ).ConnectedComponent | L < C.supp.ncard}.ncard : ℝ) * b) ≤
      b + Y.ncard := by
  obtain ⟨B, hB, hpow⟩ := hp Y
  let T := {C : (G.induce Yᶜ).ConnectedComponent | L < C.supp.ncard}
  let D := T ∩ B
  have hh : (D.ncard : ℝ) * (b * c) ≤ c * Y.ncard := by
    refine le_trans ?_ hpow
    rw [Set.ncard_eq_toFinset_card _ D.toFinite, ← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show D.toFinite.toFinset ⊆ B.toFinite.toFinset from fun _ h =>
        by simp only [Set.Finite.mem_toFinset] at h ⊢; exact h.2)
      (fun C _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine sum_le_sum ?_
    intro C hC
    simp only [Set.Finite.mem_toFinset] at hC
    have hl : L < C.supp.ncard := hC.1
    exact hbc.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hl.le) (by norm_num))
  have hd : (D.ncard : ℝ) * b ≤ Y.ncard := by
    rw [← mul_assoc, mul_comm c] at hh
    exact le_of_mul_le_mul_right hh hc
  have hsub : T ⊆ D ∪ Bᶜ := fun x hx =>
    (Classical.em (x ∈ B)).elim (fun h => Or.inl ⟨hx, h⟩) Or.inr
  have ht := (Set.ncard_le_ncard hsub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hB.1 _))
  have ht' : (T.ncard : ℝ) ≤ D.ncard + 1 := by exact_mod_cast ht
  change (T.ncard : ℝ) * b ≤ _
  linarith [mul_le_mul_of_nonneg_right ht' hb.le]

private theorem fiber_count [Finite K] (p : V → K) (U : Set V) (W : Set K)
    (hs : ∀ v, p v ∈ W → v ∈ U) (hp : ∀ k, b ≤ ({v | p v = k}.ncard : ℝ)) :
    W.ncard * b ≤ U.ncard := by
  let T (k : W) := {v | p v = k.val}
  let _ := Fintype.ofFinite W
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      h (Subtype.ext ((show p _ = i.val from hi).symm.trans hj))
  have hsub : (⋃ k, T k) ⊆ U := by
    intro v hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    exact hs v ((show p v = k.val from hk).symm ▸ k.property)
  refine le_trans ?_ (Nat.cast_le.mpr (Set.ncard_le_ncard hsub))
  rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd,
    finsum_eq_sum_of_fintype, Nat.cast_sum]
  have he : Fintype.card W = W.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← he, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun k _ => hp k.val

/-- Count the classes of a map on the marks that is constant across
all edges surviving deletion of Y. Each class initially contains a
whole cell and hence has order at least b. -/
theorem deletion [Finite K] (hp : Power G (1 / 4) c)
    (hi : LocalIndependence G f L) (hf : 0 < f) (hq : 4 * f ≤ q)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hc : 0 < c) (hb : 0 < b) (hbc : b * c ≤ (L : ℝ) ^ (1 / 4 : ℝ))
    (Y : Set V) (p : V → K)
    (hclass : ∀ k, b ≤ ({v | p v = k}.ncard : ℝ))
    (hconst : ∀ x ∉ Y, ∀ y ∉ Y, G.Adj x y → p x = p y) :
    Nat.card K * b ≤ b + 3 * Y.ncard := by
  let H := G.induce Yᶜ
  let D := {C : H.ConnectedComponent | L < C.supp.ncard}
  let U := Y ∪ Subtype.val '' together Dᶜ
  have hsmall : (together Dᶜ).ncard ≤ Y.ncard := by
    have he : Dᶜ = {C : H.ConnectedComponent | C.supp.ncard ≤ L} := by
      ext C
      simp [D]
    rw [he]
    exact small_components hi hf hq hex Y
  have hu : U.ncard ≤ Y.ncard + Y.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
      (le_trans Set.ncard_image_le hsmall) _)
  have heq (x y : ↥(Yᶜ)) (a : H.Walk x y) : p x.val = p y.val := by
    induction a with
    | nil => rfl
    | @cons u v _ h _ ih => exact (hconst u.val u.property v.val v.property h).trans ih
  let g : H.ConnectedComponent → K :=
    ConnectedComponent.lift (fun x => p x.val) (fun u v a _ => heq u v a)
  let W := g '' D
  have hW : (W.ncard : ℝ) * b ≤ b + Y.ncard :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Set.ncard_image_le) hb.le).trans
      (large_components hp hc hb hbc Y)
  have hs (v) (hv : p v ∈ Wᶜ) : v ∈ U := by
    by_cases h : v ∈ Y
    · exact Or.inl h
    · let x : ↥(Yᶜ) := ⟨v, h⟩
      exact Or.inr ⟨x, mem_together.mpr (fun hm => hv ⟨_, hm, rfl⟩), rfl⟩
  have hW' := (fiber_count p U Wᶜ hs hclass).trans (Nat.cast_le.mpr hu)
  rw [← Set.ncard_add_ncard_compl W]
  push_cast at hW' ⊢
  linarith

end Chvatal.Cells
