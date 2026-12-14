import Chvatal.Cells.Fixed
import Chvatal.Cells.Bridge

/-!
# The fixed vertices after sampling the marks

All sampled marks and all end marks of the projected tree are retained
along with their paths to the root. The bound on shallow weights applies
once per mark. The other contributions are charged to the starting marks,
even if paths overlap.
-/

noncomputable section

namespace Chvatal.Cells.Links.Division

open SimpleGraph Finset Projected
open scoped Classical

variable {V I : Type*} [Fintype V] {F J : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links F R Z d} {W : I → Finset V} (A : L.Division s W)

theorem nontrivial_labels [Nonempty R] : Nontrivial A.Label := by
  have hh : 0 < Fintype.card A.Label :=
    Fintype.card_pos_iff.mpr ⟨A.label (Classical.arbitrary R)⟩
  have he := A.even_labels
  rw [Nat.card_eq_fintype_card] at he
  obtain ⟨n, hn⟩ := he
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

variable {A} {G : SimpleGraph R} {T : Finset (Projected G A.label)}

theorem start_marks [Nonempty R] (ht : A.SpanningLayer G T)
    (hG : G ≤ J.induce R) (S : Finset R) :
    A.Starts (starts T S) J (augmented T S) := by
  let _ := A.nontrivial_labels
  constructor
  · intro i
    obtain ⟨x, hx, hi⟩ := meets T S ht.2.1 i
    exact ⟨x, hx, A.label_iff.mp hi⟩
  · intro i j h
    obtain ⟨x, hx, y, hy, hi, hj, ha⟩ := Projected.link T S h
    exact ⟨x, hx, y, hy, hi, hj, hG ha⟩

theorem start_cost (ht : A.SpanningLayer G T) {S : Finset R} (i : I)
    (hS : ∑ x ∈ S, A.cost i x ≤ (s : ℝ) ^ (19.97 : ℝ)) :
    ∑ x ∈ starts T S, A.cost i x ≤ (s : ℝ) ^ (19.97 : ℝ) + (s : ℝ) ^ (19.8 : ℝ) := by
  exact (union_bound T S (w := A.cost i) (fun _ => Nat.cast_nonneg _)).trans
    (add_le_add hS (ht.2.2.2 i))

private theorem scale_cost (hs : 1 ≤ s) (h : 2 ≤ (s : ℝ) ^ (0.01 : ℝ)) :
    (s : ℝ) ^ (19.97 : ℝ) + ((s : ℝ) ^ (19.97 : ℝ) + (s : ℝ) ^ (19.8 : ℝ)) ≤
      2 * (s : ℝ) ^ (19.98 : ℝ) := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr (show 0 < s from hs)
  have h₁ := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ s by exact_mod_cast hs)
    (show (19.8 : ℝ) ≤ 19.98 by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (19.97 : ℝ))
  rw [← Real.rpow_add hp, show (0.01 : ℝ) + 19.97 = 19.98 by norm_num] at h₂
  linarith

/-- The matching data and the ball condition for the private trees,
assuming the sole weighted bound on the sampled set. Toughness and the
two hits on each list are separate conditions for the contact matching. -/
theorem fixed_vertices [Nonempty R] (ht : A.SpanningLayer G T)
    (hdis : Disjoint R Z) (hle : F ≤ J) (hG : G ≤ J.induce R)
    (hs : 1 ≤ s) (h : 2 ≤ (s : ℝ) ^ (0.01 : ℝ)) (S : Finset R)
    (hS : ∀ i, ∑ x ∈ S, A.cost i x ≤ (s : ℝ) ^ (19.97 : ℝ)) :
    ∃ C : RetainedCells J (augmented T S),
      Even C.Q.ncard ∧ C.Q ⊆ R ∪ Z ∧
      (∀ i, ((C.Q ∩ ↑(W i)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ)) ∧
      ∀ x ∈ S, x.val ∈ C.mark (A.label x) := by
  have hh := start_marks ht hG S
  refine ⟨A.retain hdis hle hh, retained_even hdis hle hh, retained_subset hdis hle hh,
    fun i => ?_, fun _ hx => retained_mark hdis hle hh (subset_starts T S hx)⟩
  exact (retained_cost hdis hle hh i).trans
    ((add_le_add le_rfl (start_cost ht i (hS i))).trans (scale_cost hs h))

end Chvatal.Cells.Links.Division
