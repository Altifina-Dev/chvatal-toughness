import Chvatal.Outside.Flow
import Chvatal.Toughness
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# The deficient sets in the edge assignment lemma

We maximize the union of the pieces selected so far, subject to a bound
on the extra vertices in the set Z. The expansion hypothesis then bounds
Z once and for all.
-/

namespace Chvatal.Outside

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {U C X O : I → Set V}
    {l : I → ℕ} {P : ℕ} {r : ℝ} {W Y Z : Set V}

/-- Unions of disjoint and mutually anticomplete pieces, each contained
in a member of U with the exceptions C removed. -/
inductive Pieces (G : SimpleGraph V) (U C : I → Set V) : Set V → Prop
  | empty : Pieces G U C ∅
  | add {A B : Set V} {i : I} (old : Pieces G U C A)
      (sub : B ⊆ U i \ C i) (disj : Disjoint A B)
      (sep : Disjoint (neighbors G A) B) : Pieces G U C (A ∪ B)

structure Data (G : SimpleGraph V) (U C : I → Set V) (l : I → ℕ) (P : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  one : 1 ≤ P
  size : 100 * r ≤ P
  demand : ∀ i, l i ≤ r * (U i).ncard
  exceptions : ∀ i, P * (C i).ncard ≤ 2 * l i
  expand : ∀ Y, Pieces G U C Y → 100 * r * Y.ncard ≤ (neighbors G Y \ Y).ncard

structure Stage (G : SimpleGraph V) (U C : I → Set V) (r : ℝ) (W Y Z : Set V) : Prop where
  pieces : Pieces G U C Y
  init : W ⊆ Z
  sub : Y ⊆ Z
  closed : neighbors G Y ⊆ Z
  extra : ((Z \ Y).ncard : ℝ) ≤ W.ncard + 16 * r * Y.ncard

private lemma exceptions_small (D : Data G U C l P r) {i : I}
    (h : P * (X i).ncard + (O i).ncard < l i) :
    4 * ((X i).ncard + (C i).ncard) ≤ (U i).ncard := by
  have he := D.exceptions i
  have h1 : P * (4 * ((X i).ncard + (C i).ncard)) ≤ 12 * l i := by
    rw [mul_left_comm P 4, Nat.mul_add P]
    omega
  have h2 : (12 : ℝ) * (l i : ℝ) ≤ (P : ℝ) * (U i).ncard := by
    have hu : (0 : ℝ) ≤ (U i).ncard := Nat.cast_nonneg _
    have hl := D.demand i
    have hb : 12 * r ≤ (P : ℝ) := by linarith [D.pos, D.size]
    linarith [mul_le_mul_of_nonneg_right hb hu]
  have h3 : 12 * l i ≤ P * (U i).ncard := by exact_mod_cast h2
  exact Nat.le_of_mul_le_mul_left (h1.trans h3) D.one

private lemma cost_small (D : Data G U C l P r) {i : I}
    (h : P * (X i).ncard + (O i).ncard < l i) :
    (X i).ncard + (C i).ncard + (O i).ncard ≤ 4 * l i := by
  have he := D.exceptions i
  have hx := Nat.le_mul_of_pos_left (X i).ncard D.one
  have hc := Nat.le_mul_of_pos_left (C i).ncard D.one
  omega

variable [Finite V]

/-- Every deficient group that is still more than half outside Z supplies
a piece containing at least a quarter of its vertices. -/
lemma quarter (D : Data G U C l P r) {i : I}
    (h : P * (X i).ncard + (O i).ncard < l i)
    (hz : (U i).ncard < 2 * (U i \ Z).ncard) :
    (U i).ncard ≤ 4 * ((U i \ Z) \ (X i ∪ C i)).ncard := by
  have he := exceptions_small D h
  have h1 := Set.ncard_union_le (X i) (C i)
  have h2 := Set.le_ncard_sdiff (X i ∪ C i) (U i \ Z)
  omega

private lemma extras_after_step (Y Z U X C O : Set V) :
    ((Z ∪ U ∪ O) \ (Y ∪ ((U \ Z) \ (X ∪ C)))).ncard ≤
      (Z \ Y).ncard + (X.ncard + C.ncard + O.ncard) := by
  have hs : ((Z ∪ U ∪ O) \ (Y ∪ ((U \ Z) \ (X ∪ C)))) ⊆
      (Z \ Y) ∪ (X ∪ C ∪ O) := by
    intro x h
    simp only [Set.mem_sdiff, Set.mem_union] at *
    tauto
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _))

theorem Stage.bound (D : Data G U C l P r) (s : Stage G U C r W Y Z) :
    2 * r * Z.ncard ≤ (P : ℝ) * W.ncard := by
  have h1 : (100 : ℝ) * r * Y.ncard ≤ ((Z \ Y).ncard : ℝ) :=
    (D.expand Y s.pieces).trans (by
      exact_mod_cast Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left s.closed))
  have h2 : (84 : ℝ) * r * Y.ncard ≤ (W.ncard : ℝ) := by linarith [s.extra]
  have h3 : (Z.ncard : ℝ) = ((Z \ Y).ncard : ℝ) + Y.ncard := by
    have e : (Z \ Y).ncard + Y.ncard = Z.ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left, Set.sdiff_union_of_subset s.sub]
    exact_mod_cast e.symm
  have hp : (1 : ℝ) ≤ P := by exact_mod_cast D.one
  have h4 : 2 + 32 * r ≤ 42 * (P : ℝ) := by linarith [D.size]
  have h5 : 2 * r ≤ (P : ℝ) / 2 := by linarith [D.size, D.pos]
  have h6 : 0 ≤ r * Y.ncard := mul_nonneg D.pos.le (Nat.cast_nonneg _)
  rw [h3]
  linarith only [mul_le_mul_of_nonneg_left s.extra D.pos.le,
    mul_le_mul_of_nonneg_right h4 h6, mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg W.ncard),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]

theorem advance (D : Data G U C l P r) (s : Stage G U C r W Y Z)
    {i : I} (hc : Covers G U W X O i)
    (h : P * (X i).ncard + (O i).ncard < l i)
    (hz : (U i).ncard < 2 * (U i \ Z).ncard) :
    ∃ Y' Z', Stage G U C r W Y' Z' ∧ Y.ncard < Y'.ncard := by
  let B := (U i \ Z) \ (X i ∪ C i)
  have hB : (U i).ncard ≤ 4 * B.ncard := quarter D h hz
  have hp : 0 < (U i).ncard := by
    have := Set.ncard_le_ncard (show U i \ Z ⊆ U i from Set.sdiff_subset)
    omega
  have hdis : Disjoint Z B := Set.disjoint_left.mpr fun _ hZ hb ↦ hb.1.2 hZ
  have hdis' := hdis.mono_left s.sub
  have he := Set.ncard_union_eq hdis'
  refine ⟨Y ∪ B, Z ∪ U i ∪ O i, ?_, by omega⟩
  refine ⟨.add (i := i) s.pieces (fun _ hb ↦ ⟨hb.1.1,fun e ↦ hb.2 (.inr e)⟩)
    hdis' (hdis.mono_left s.closed), fun _ hw ↦ .inl (.inl (s.init hw)), ?_, ?_, ?_⟩
  · rintro x (hy|hb)
    · exact .inl (.inl (s.sub hy))
    · exact .inl (.inr hb.1.1)
  · rintro y ⟨x, hx, e⟩
    rcases hx with hx | hb
    · exact .inl (.inl (s.closed ⟨x,hx,e⟩))
    by_cases hy : y ∈ U i
    · exact .inl (.inr hy)
    rcases hc x hb.1.1 y hy e with hx | ho | hw
    · exact (hb.2 (.inl hx)).elim
    · exact .inr ho
    · exact .inl (.inl (s.init hw))
  · have hh : ((Z ∪ U i ∪ O i) \ (Y ∪ B)).ncard ≤ (Z \ Y).ncard + 4 * l i :=
      (extras_after_step _ _ _ _ _ _).trans (Nat.add_le_add_left (cost_small D h) _)
    have hh' : (((Z ∪ U i ∪ O i) \ (Y ∪ B)).ncard : ℝ) ≤
        ((Z \ Y).ncard : ℝ) + 4 * (l i : ℝ) := by exact_mod_cast hh
    have hB' : ((U i).ncard : ℝ) ≤ 4 * (B.ncard : ℝ) := by exact_mod_cast hB
    rw [he, Nat.cast_add]
    linarith only [s.extra, hh', D.demand i, mul_le_mul_of_nonneg_left hB' D.pos.le]

/-- One set Z simultaneously covers half of every deficient group. -/
theorem cover_deficient (D : Data G U C l P r) (W : Set V) :
    ∃ Z : Set V, 2 * r * Z.ncard ≤ (P : ℝ) * W.ncard ∧
      ∀ (X O : I → Set V) i, Covers G U W X O i →
        P * (X i).ncard + (O i).ncard < l i → (U i).ncard ≤ 2 * (U i ∩ Z).ncard := by
  let T : Set (Set V) := {Y | ∃ Z, Stage G U C r W Y Z}
  have ht : T.Nonempty := by
    refine ⟨∅, W, .empty, Set.Subset.rfl, Set.empty_subset _, ?_, ?_⟩
    · simp [neighbors]
    · simp
  obtain ⟨Y, ⟨Z,hZ⟩, hmax⟩ := Set.Finite.exists_maximalFor Set.ncard T T.toFinite ht
  refine ⟨Z, hZ.bound D, ?_⟩
  intro X O i hc h
  by_contra! hsmall
  have he : (U i \ Z).ncard + (U i ∩ Z).ncard = (U i).ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]
  have hz : (U i).ncard < 2 * (U i \ Z).ncard := by omega
  obtain ⟨Y',Z',hs,hlt⟩ := advance D hZ hc h hz
  exact hlt.not_ge (hmax (j := Y') ⟨Z',hs⟩ hlt.le)

end Chvatal.Outside
