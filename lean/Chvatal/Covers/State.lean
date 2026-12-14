import Chvatal.Covers.Best

/-! # Named positions and changing the position of one name -/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V N : Type*} [Fintype V] [Fintype N] {T : Setup V} {H : SimpleGraph V}

structure State (T : Setup V) (N : Type*) [Fintype N] where
  graph : SimpleGraph V
  pos : N → V
  best : Best T graph
  balance : ∀ v, deg graph v + ∑ i, hit v (pos i) = T.demand v

namespace State

variable (s : State T N)

lemma count (v : V) :
    deg s.graph v + {i | s.pos i = v}.ncard = T.demand v := by
  classical
  have he := s.balance v
  have hh : {i | s.pos i = v} = (↑{i ∈ (univ : Finset N) | v = s.pos i} : Set N) := by
    ext i
    simp [eq_comm]
  rw [hh,Set.ncard_coe_finset]
  simpa only [hit,← sum_filter,sum_const,smul_eq_mul,mul_one] using he

lemma deficient (i : N) : deg s.graph (s.pos i) < T.demand (s.pos i) := by
  have hh : 0 < {j | s.pos j = s.pos i}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,rfl⟩
  have := s.count (s.pos i)
  omega

lemma tip (i : N) : Tip s.graph (s.pos i) :=
  Nat.le_of_lt_succ ((s.deficient i).trans_le (T.bound _))

variable [DecidableEq N]

noncomputable def move (i : N) (v : V) (hh : Legal T H)
    (hs : Shift s.graph H (s.pos i) v) : State T N where
  graph := H
  pos := Function.update s.pos i v
  best := s.best.shift hh hs (s.deficient i)
  balance w := by
    have h := s.balance w
    have he := hs w
    rw [← sum_erase_add _ _ (mem_univ i),Function.update_self]
    rw [← sum_erase_add _ _ (mem_univ i)] at h
    have ht : ∑ j ∈ univ.erase i, hit w (Function.update s.pos i v j) =
        ∑ j ∈ univ.erase i, hit w (s.pos j) :=
      sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [ht]
    omega

end State
end Chvatal.Covers
