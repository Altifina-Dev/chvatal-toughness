import Chvatal.Cells.Assignment
import Chvatal.Join.Mixed
import Chvatal.Cuts.Ready

/-!
# Disjoint triples for the last rotations

Choose the center set by sampling the lists of neighbors in B.
The count into C and the upper count into the chosen set then give
an injection from the two required neighbors of each center.
-/

noncomputable section

namespace Chvatal.LocalHall

open Finset Filter Join.Sample SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {B C : Set V} {β τ : ℝ} {f : ℕ}

structure Triples (F : SimpleGraph V) (B C : Set V) (β : ℝ) (f : ℕ) where
  centers : Set V
  subset : centers ⊆ B
  count : ∀ x, β * (β/100) * f / 2 ≤ ((centers ∩ F.neighborSet x).ncard : ℝ) ∧
    ((centers ∩ F.neighborSet x).ncard : ℝ) ≤ 2 * (β/100) * f
  side : ↥centers × Fin 2 ↪ C
  adjacent : ∀ j, F.Adj j.1.val (side j).val
  apart : Disjoint B C

private theorem scale_draw {l : ℕ} (ht : 0 < τ) (ht' : τ ≤ 1) (h : Scale.{u,u,0} ht ht' l)
    (S : V → Finset V) (hS : Ordinary l S (fun x => (S x).card)) :
    ∃ W, Balanced τ S (fun x => (S x).card) W := by
  obtain ⟨w, hw, _⟩ := h.choose hS (fun _ : Empty => ∅) (fun _ => ∅) (fun _ => 0)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun x r => by simp [tests, LocalLemma.testsAt]; positivity)
  exact ⟨_, hw⟩

private theorem ordinary_lists (β : ℝ) (hb : 0 < β) (l : ℕ) :
    ∀ᶠ f : ℕ in atTop, ∀ {V : Type u} [Fintype V] (F : SimpleGraph V) (B : Set V),
      (∀ x, (F.neighborSet x).ncard ≤ f) →
      (∀ x, β * f ≤ ((B ∩ F.neighborSet x).ncard : ℝ)) →
      Ordinary l (fun x => (B ∩ F.neighborSet x).toFinite.toFinset)
        (fun x => (B ∩ F.neighborSet x).ncard) := by
  filter_upwards [Cuts.eventually_cast (l / β), Cuts.eventually_cast (1 / β^2)]
    with f hl hf
  intro V _ F B hd hB
  have hh : (l : ℝ) ≤ β * f := (div_le_iff₀' hb).mp hl
  refine ⟨fun x => (Set.ncard_eq_toFinset_card _).ge, fun x => Nat.cast_le.mp
    (hh.trans (hB x)), ?_⟩
  intro v r
  let T := tests (fun x => (B ∩ F.neighborSet x).toFinite.toFinset)
    (fun x => (B ∩ F.neighborSet x).ncard) v r
  by_cases hn : T.Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hu : (↑T : Set V) ⊆ F.neighborSet v := by
      intro y hy
      have hy' := (Set.Finite.mem_toFinset _).mp (mem_filter.mp (mem_filter.mp hy).1).2
      exact Adj.symm hy'.2
    have hr : β * f ≤ (r : ℝ) := by rw [← (mem_filter.mp hx).2]; exact hB x
    have hc : f ≤ r ^ 2 := by
      have hpos := (div_le_iff₀ (by positivity : 0 < β^2)).mp hf
      have hbound := mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α := ℝ) f)
      have hh' : (f : ℝ) ≤ (r : ℝ) ^ 2 := by
        linarith only [hbound, pow_le_pow_left₀ (by positivity) hr 2]
      exact_mod_cast hh'
    have hz : r ≠ 0 := by
      have hf' : 0 < f := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hf)
      intro he
      simp [he] at hc
      omega
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hu).trans ((hd v).trans (hc.trans (pow_le_pow_right₀
      (Nat.pos_of_ne_zero hz) (by decide))))
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

theorem triples (hb : 0 < β) (hb' : β ≤ 1) :
    ∀ᶠ f : ℕ in atTop, ∀ {V : Type u} [Fintype V] (F : SimpleGraph V) (B C : Set V),
      Disjoint B C → (∀ x, (F.neighborSet x).ncard ≤ f) →
      (∀ x, β * f ≤ ((B ∩ F.neighborSet x).ncard : ℝ)) →
      (∀ x, β * f ≤ ((C ∩ F.neighborSet x).ncard : ℝ)) →
      Nonempty (Triples F B C β f) := by
  have ht : 0 < β / 100 := by positivity
  have ht' : β / 100 ≤ 1 := by linarith
  obtain ⟨l, hl⟩ := scale.{u,u,0} ht ht'
  filter_upwards [eventually_ge_atTop 1, ordinary_lists β hb l] with f hf ho
  intro V _ F B C hdis hd hB hC
  let S := fun x => (B ∩ F.neighborSet x).toFinite.toFinset
  have hS (x) : (S x).card = (B ∩ F.neighborSet x).ncard :=
    (Set.ncard_eq_toFinset_card _).symm
  obtain ⟨W, hw⟩ := scale_draw ht ht' hl S (by simpa only [hS] using ho F B hd hB)
  let T := B ∩ (↑W : Set V)
  have hc (x) : β * (β/100) * f / 2 ≤ ((T ∩ F.neighborSet x).ncard : ℝ) ∧
      ((T ∩ F.neighborSet x).ncard : ℝ) ≤ 2 * (β/100) * f := by
    have he : T ∩ F.neighborSet x = (↑(S x ∩ W) : Set V) := by
      ext y
      simp [T, S, and_assoc, and_left_comm, and_comm]
    have hn := (hw x).2 (by linarith [Nat.cast_nonneg (α := ℝ) (S x).card])
    have hu := (hw x).1
    rw [he, Set.ncard_coe_finset]
    simp only [hS] at hn hu
    refine ⟨?_, hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((Set.ncard_le_ncard Set.inter_subset_right).trans (hd x))) (by positivity))⟩
    linarith only [hn, mul_le_mul_of_nonneg_left (hB x) ht.le]
  obtain ⟨side, hs⟩ := Cells.assign_connectors (G := F) (R := T) (Z := C) (d := 2)
    (show 0 < 2 * (β/100) * f by positivity) (fun x _ => le_trans (by
      push_cast
      linarith only [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) f)]) (hC x))
    (fun x _ => (hc x).2)
  exact ⟨T, Set.inter_subset_left, hc, side, hs, hdis⟩

end Chvatal.LocalHall
