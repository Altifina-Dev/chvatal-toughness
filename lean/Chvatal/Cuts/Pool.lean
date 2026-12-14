import Chvatal.Cuts.Power

/-!
# Pooling finite families over arbitrarily many scales

The union is finite because the objects under consideration lie in
a finite type. For each object one witnessing scale is enough.
-/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {X : Type*} [Finite X]

noncomputable def pool (F : ℕ → Finset X) : Finset X :=
  {x | ∃ n, x ∈ F n}.toFinite.toFinset

@[simp] lemma mem_pool {F : ℕ → Finset X} {x : X} :
    x ∈ pool F ↔ ∃ n, x ∈ F n := by simp [pool]

lemma share_sum {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    (∑ i ∈ range m, z / 2^(i+1)) ≤ z := by
  have he : (∑ i ∈ range m, z / 2^(i+1)) = z - z/2^m := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem pool_bound {z : ℝ} (hz : 0 ≤ z) (F : ℕ → Finset X) (p : X → Prop)
    [DecidablePred p] (h : ∀ i, ((F i |>.filter p).card : ℝ) ≤ z / 2^(i+1)) :
    (((pool F).filter p).card : ℝ) ≤ z := by
  let S := (pool F).filter p
  let I (x : X) := if hx : x ∈ S then (mem_pool.mp (mem_filter.mp hx).1).choose else 0
  let m := S.sup I + 1
  have hs : S ⊆ (range m).biUnion (fun i ↦ (F i).filter p) := by
    intro x hx
    refine mem_biUnion.mpr ⟨I x,mem_range.mpr (Nat.lt_succ_of_le (le_sup hx)),
      mem_filter.mpr ⟨?_,(mem_filter.mp hx).2⟩⟩
    simp only [I,dite_eq_left hx]
    exact (mem_pool.mp (mem_filter.mp hx).1).choose_spec
  calc
    _ ≤ ∑ i ∈ range m, (((F i).filter p).card : ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ i ∈ range m, z / 2^(i+1) := sum_le_sum (fun i _ ↦ h i)
    _ ≤ _ := share_sum hz m

end Chvatal.Cuts
