import Chvatal.LocalLemma.Specifications
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Separated sequences of pivots

Each name has a collection of sequences, and every sequence has a
set of possible final positions. The positions of all pairs of a
name and a sequence are disjoint. The same choice of sequences will
therefore avoid all related pairs, no matter which branches are taken
during the actual rotations.
-/

noncomputable section

namespace Chvatal.LocalHall

open Finset LocalLemma
open scoped Classical

variable {N A B V : Type*} [Fintype N] [Fintype A] [Fintype B] [Finite V] {d : ℕ}

private theorem incidences (R : N × A → N × A → Prop) (hs : ∀ x y, R x y → R y x)
    (h : ∀ x, {y | R x y}.ncard ≤ d) (n : N) :
    {z : (N × A) × (N × A) | R z.1 z.2 ∧ (z.1.1 = n ∨ z.2.1 = n)}.ncard ≤
      2 * (Fintype.card A * d) := by
  let T (a : A) := {z : (N × A) × (N × A) | z.1 = (n,a) ∧ R z.1 z.2}
  let U := ⋃ a, T a
  have ht (a) : (T a).ncard ≤ d := by
    refine le_trans (Set.ncard_le_ncard_of_injOn Prod.snd ?_ ?_) (h (n,a))
    · intro z hz
      exact hz.1 ▸ hz.2
    · intro z hz y hy he
      exact Prod.ext (hz.1.trans hy.1.symm) he
  have hu : U.ncard ≤ Fintype.card A * d :=
    (Set.ncard_iUnion_le_of_fintype T).trans ((sum_le_sum
      (s := univ) (fun a _ => ht a)).trans_eq (by simp))
  have hc : {z : (N × A) × (N × A) | R z.1 z.2 ∧ (z.1.1 = n ∨ z.2.1 = n)} ⊆
      U ∪ Prod.swap '' U := by
    rintro z ⟨hz, he | he⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨z.1.2, Prod.ext he rfl, hz⟩)
    · exact Or.inr ⟨z.swap, Set.mem_iUnion.mpr
        ⟨z.2.2, Prod.ext he rfl, hs _ _ hz⟩, rfl⟩
  rw [two_mul]
  exact (Set.ncard_le_ncard hc).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add hu (le_trans Set.ncard_image_le hu)))

theorem avoid_pairs [Nonempty A] (R : N × A → N × A → Prop)
    (hs : ∀ x y, R x y → R y x) (hne : ∀ x y, R x y → x.1 ≠ y.1)
    (h : ∀ x, {y | R x y}.ncard ≤ d) (hd : 32 * d ≤ Fintype.card A) :
    ∃ a : N → A, ∀ n m, ¬ R (n,a n) (m,a m) := by
  let W := {z : (N × A) × (N × A) | R z.1 z.2}
  let S (w : W) : Finset N := {w.val.1.1, w.val.2.1}
  let v (w : W) (n : N) := if n = w.val.1.1 then w.val.1.2 else w.val.2.2
  have hp : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let D : ProductLaw (fun _ : N => A) := {
    mass _ _ := (Fintype.card A : ℝ)⁻¹
    nonneg _ _ := by positivity
    total _ := by rw [sum_const, nsmul_eq_mul, card_univ, mul_inv_cancel₀ hp.ne'] }
  have hw (w : W) : D.doubled (S w) (v w) = (2 * (Fintype.card A : ℝ)⁻¹) ^ 2 := by
    simp [ProductLaw.doubled, S, D, hne _ _ w.property, sq]
  have hc (n : N) : (testsAt S n).card ≤ 2 * (Fintype.card A * d) := by
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      (incidences R hs h n)
    intro w hw
    exact ⟨w.property, by simpa [S, eq_comm] using (mem_filter.mp hw).2⟩
  have hl (n : N) : load S (fun w => D.doubled (S w) (v w)) n ≤ 1 / 4 := by
    simp only [load, hw, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc n)) (by positivity)).trans ?_
    have hd' : 32 * (d : ℝ) ≤ Fintype.card A := by exact_mod_cast hd
    push_cast
    field_simp
    linarith
  obtain ⟨a, ha⟩ := D.law.nonempty_of_pos
    (D.avoid_specifications S v (fun _ => ⟨_, mem_insert_self _ _⟩) hl)
  refine ⟨a, fun n m hnm => ?_⟩
  let w : W := ⟨((n,a n),(m,a m)), hnm⟩
  have hn : n ≠ m := hne _ _ hnm
  apply ha w (mem_univ _)
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · simp [v, w]
  · rw [mem_singleton.mp hk]
    simp [v, w, hn.symm]

theorem separate_sequences [Nonempty A] (site : (N × A) × B ↪ V)
    (R : V → V → Prop) (hs : ∀ x y, R x y → R y x)
    (h : ∀ x, {y | R x y}.ncard ≤ d)
    (hd : 32 * (Fintype.card B * d) ≤ Fintype.card A) :
    ∃ a : N → A, ∀ n m, n ≠ m → ∀ i j, ¬ R (site ((n,a n),i)) (site ((m,a m),j)) := by
  let bad (x y : N × A) := x.1 ≠ y.1 ∧ ∃ i j, R (site (x,i)) (site (y,j))
  have hb (x y) : bad x y → bad y x := by
    rintro ⟨hne, i, j, he⟩
    exact ⟨hne.symm, j, i, hs _ _ he⟩
  have hc (x) : {y | bad x y}.ncard ≤ Fintype.card B * d := by
    let T (i : B) := {z | R (site (x,i)) (site z)}
    have ht (i) : (T i).ncard ≤ d := le_trans
      (Set.ncard_le_ncard_of_injOn site (fun _ he => he) site.injective.injOn) (h _)
    have hsub : {y | bad x y} ⊆ Prod.fst '' (⋃ i, T i) := by
      rintro y ⟨_, i, j, he⟩
      exact ⟨(y,j), Set.mem_iUnion.mpr ⟨i, he⟩, rfl⟩
    exact (Set.ncard_le_ncard hsub).trans (le_trans Set.ncard_image_le
      ((Set.ncard_iUnion_le_of_fintype T).trans ((sum_le_sum (s := univ)
        (fun i _ => ht i)).trans_eq (by simp))))
  obtain ⟨a, ha⟩ := avoid_pairs bad hb (fun _ _ h => h.1) hc hd
  exact ⟨a, fun n m hnm i j he => ha n m ⟨hnm, i, j, he⟩⟩

end Chvatal.LocalHall
