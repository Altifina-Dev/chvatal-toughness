import Chvatal.Outside.Greedy

/-! # Simultaneous edge assignment (Lemma 3.2) -/

namespace Chvatal.Outside

open SimpleGraph

variable {V I : Type*} [Finite V] [Finite I] {G : SimpleGraph V} {U C : I → Set V}
    {l : I → ℕ} {P M : ℕ} {r : ℝ}

/-- Count memberships in Z first by groups and then by vertices. -/
theorem incidence (T : Finset I) (Z : Set V)
    (hm : ∀ v, {i | v ∈ U i}.ncard ≤ M) :
    ∑ i ∈ T, (U i ∩ Z).ncard ≤ M * Z.ncard := by
  classical
  let R : Set (I × V) := {p | p.2 ∈ U p.1 ∧ p.2 ∈ Z}
  let F (v : V) := (fun i ↦ (i,v)) '' {i | v ∈ U i}
  have hh : ∀ i ∈ T, ∀ v ∈ U i ∩ Z, (i,v) ∈ R := fun _ _ _ h ↦ h
  have hs : R ⊆ ⋃ v ∈ Z.toFinite.toFinset, F v := by
    rintro ⟨i,v⟩ ⟨hi,hz⟩
    refine Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨?_,i,hi,rfl⟩⟩
    simpa using hz
  apply (sum_fibers T _ hh).trans
  apply (Set.ncard_le_ncard hs).trans
  apply (Finset.set_ncard_biUnion_le _ _).trans
  have hb : ∀ v ∈ Z.toFinite.toFinset, (F v).ncard ≤ M :=
    fun v _ ↦ (Set.ncard_image_le).trans (hm v)
  have := Finset.sum_le_card_nsmul _ _ _ hb
  simpa only [smul_eq_mul, ← Set.ncard_eq_toFinset_card, Nat.mul_comm] using this

theorem Data.bound (D : Data G U C l P r)
    (hm : ∀ v, {i | v ∈ U i}.ncard ≤ M) : Bound G U l P (P * M) := by
  intro T W X O hc
  obtain ⟨Z,hz,hs⟩ := cover_deficient D W
  let c (i : I) := P * (X i).ncard + (O i).ncard
  have hh (i : I) (hi : i ∈ T) :
      (l i : ℝ) ≤ (c i : ℝ) + 2 * r * (U i ∩ Z).ncard := by
    by_cases h : c i < l i
    · have hsmall : ((U i).ncard : ℝ) ≤ 2 * ((U i ∩ Z).ncard : ℝ) := by
        exact_mod_cast hs X O i (hc i hi) h
      linarith only [D.demand i, Nat.cast_nonneg (α := ℝ) (c i),
        mul_le_mul_of_nonneg_left hsmall D.pos.le]
    · have he : (l i : ℝ) ≤ c i := by exact_mod_cast le_of_not_gt h
      exact he.trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) D.pos.le) (Nat.cast_nonneg _)))
  have hb : ∑ i ∈ T, ((U i ∩ Z).ncard : ℝ) ≤ (M : ℝ) * Z.ncard := by
    exact_mod_cast incidence T Z hm
  have hr : 2 * r * ∑ i ∈ T, ((U i ∩ Z).ncard : ℝ) ≤
      (P : ℝ) * M * W.ncard := by
    linarith only [mul_le_mul_of_nonneg_left hb D.pos.le,
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have he := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have h := he.trans (add_le_add le_rfl hr)
  change ∑ i ∈ T, l i ≤ ∑ i ∈ T, c i + P * M * W.ncard
  exact_mod_cast h

/-- The demands may be any integers below the real bounds. In particular
one can take the floors used in the paper. -/
theorem assign (D : Data G U C l P r)
    (hm : ∀ v, {i | v ∈ U i}.ncard ≤ M) : Nonempty (Selection G U l P (P * M)) :=
  choose_edges (D.bound hm)

end Chvatal.Outside
