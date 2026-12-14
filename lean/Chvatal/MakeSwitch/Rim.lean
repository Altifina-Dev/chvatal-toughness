import Chvatal.MakeSwitch.Basic

/-!
# An explicit choice of disjoint pairs on an even cycle

For a cycle of length 2m + 4 starting at a, join the two vertices at
distance i from a along the cycle for i from 1 to m. This leaves a, its
opposite, and the two neighbors of the opposite as terminals.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a v : V} {m : ℕ} {C : G.Walk a a}

/-- Positions on the two arcs away from the access terminal, indexed from zero. -/
def position (g i : ℕ) : Bool → ℕ
  | false => i + 1
  | true => g - (i + 1)

def point (C : G.Walk a a) (i : ℕ) (t : Bool) : V :=
  C.getVert (position C.length i t)

def opposite (C : G.Walk a a) (m : ℕ) : V := C.getVert (m + 2)

structure Rim (C : G.Walk a a) (m : ℕ) : Prop where
  cycle : C.IsCycle
  length : C.length = 2 * m + 4

namespace Rim

variable (R : Rim C m)

include R

lemma point_inj {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) {s t : Bool}
    (h : point C i s = point C j t) : i = j ∧ s = t := by
  have hg := R.length
  have he : position C.length i s = position C.length j t :=
    R.cycle.getVert_injOn' (by rw [Set.mem_ofPred_eq]; cases s <;> simp only [position] <;> omega)
      (by rw [Set.mem_ofPred_eq]; cases t <;> simp only [position] <;> omega) h
  cases s <;> cases t <;> simp [position] at he ⊢ <;> omega

lemma point_ne_start {i : ℕ} (hi : i ≤ m) (t : Bool) : point C i t ≠ a := by
  intro he
  have hg := R.length
  have hz : position C.length i t = 0 := R.cycle.getVert_injOn'
    (by rw [Set.mem_ofPred_eq]; cases t <;> simp only [position] <;> omega)
    (by rw [Set.mem_ofPred_eq]; omega) (he.trans C.getVert_zero.symm)
  cases t <;> simp only [position] at hz <;> omega

lemma opposite_ne_start : opposite C m ≠ a := by
  intro he
  have hg := R.length
  have hz : m + 2 = 0 := R.cycle.getVert_injOn'
    (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) (he.trans C.getVert_zero.symm)
  omega

lemma opposite_ne_point {i : ℕ} (hi : i ≤ m) (t : Bool) : opposite C m ≠ point C i t := by
  intro he
  have hg := R.length
  have hz : m + 2 = position C.length i t := R.cycle.getVert_injOn'
    (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; cases t <;> simp only [position] <;> omega) he
  cases t <;> simp [position] at hz <;> omega

lemma start_adj (t : Bool) : G.Adj a (point C 0 t) := by
  have hg := R.length
  cases t
  · simpa [point, position] using C.adj_getVert_succ (i := 0) (by omega)
  · have h := (C.adj_getVert_succ (i := C.length - 1) (by omega)).symm
    rw [Nat.sub_add_cancel (by omega : 1 ≤ C.length), C.getVert_length] at h
    exact h

lemma step_adj {i : ℕ} (hi : i < m) (t : Bool) :
    G.Adj (point C i t) (point C (i + 1) t) := by
  have hg := R.length
  cases t
  · exact C.adj_getVert_succ (i := i + 1) (by omega)
  · have h := (C.adj_getVert_succ (i := C.length - (i + 2)) (by omega)).symm
    rw [show C.length - (i + 2) + 1 = C.length - (i + 1) by omega] at h
    exact h

lemma last_adj (t : Bool) : G.Adj (point C m t) (opposite C m) := by
  have hg := R.length
  cases t
  · exact C.adj_getVert_succ (i := m + 1) (by omega)
  · have h := (C.adj_getVert_succ (i := m + 2) (by omega)).symm
    rw [show m + 2 + 1 = C.length - (m + 1) by omega] at h
    exact h

lemma point_mem {i : ℕ} (hi : i ≤ m) (t : Bool) : point C i t ∈ C.support := by
  have hg := R.length
  exact Walk.mem_support_iff_exists_getVert.mpr
    ⟨position C.length i t, rfl, by cases t <;> simp only [position] <;> omega⟩

lemma opposite_mem : opposite C m ∈ C.support := by
  have hg := R.length
  exact Walk.mem_support_iff_exists_getVert.mpr ⟨m + 2, rfl, by omega⟩

end Rim

/-- One path for each pair, internally away from the cycle. -/
structure Joins (C : G.Walk a a) (m : ℕ) where
  walk : ∀ i : Fin m, G.Walk (point C i.val false) (point C i.val true)
  simple : ∀ i, (walk i).IsPath
  disjoint : ∀ i j x, x ∈ (walk i).support → x ∈ (walk j).support → i = j
  off : ∀ i x, x ∈ (walk i).support → x ∈ C.support → ∃ t, x = point C i.val t

namespace Joins

variable (P : Joins C m)

/-- The common vertex set after using the first k joining paths. -/
def past (k : ℕ) : Set V := {x | x = a ∨ ∃ i : Fin m, i.val < k ∧ x ∈ (P.walk i).support}

lemma past_zero : P.past 0 = {a} := by ext; simp [past]

lemma past_succ {k} (hk : k < m) :
    P.past (k + 1) = P.past k ∪ {x | x ∈ (P.walk ⟨k, hk⟩).support} := by
  ext x
  constructor
  · rintro (ha | ⟨i, hi, hx⟩)
    · exact .inl (.inl ha)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
      · exact .inl (.inr ⟨i, hi', hx⟩)
      · have he : i = ⟨k, hk⟩ := Fin.ext hi'
        exact .inr (he ▸ hx)
  · rintro ((ha | ⟨i, hi, hx⟩) | hx)
    · exact .inl ha
    · exact .inr ⟨i, by omega, hx⟩
    · exact .inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hx⟩

lemma past_bound {B : ℕ} (hl : ∀ i, (P.walk i).length ≤ B)
    {k : ℕ} (hk : k ≤ m) : (P.past k).ncard ≤ 1 + k * (B + 1) := by
  induction k with
  | zero => simp [P.past_zero]
  | succ k ih =>
    rw [P.past_succ hk, Nat.succ_mul, ← Nat.add_assoc]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ih (by omega))
      ((ncard_support_le _).trans (Nat.add_le_add_right (hl _) _)))

variable (R : Rim C m)

include R

lemma point_fresh {k : ℕ} (hk : k ≤ m) (t : Bool) : point C k t ∉ P.past k := by
  rintro (he | ⟨i, hi, hx⟩)
  · exact R.point_ne_start hk t he
  · obtain ⟨s, he⟩ := P.off i _ hx (R.point_mem hk t)
    exact hi.ne (R.point_inj hk i.isLt.le he).1.symm

lemma opposite_fresh : opposite C m ∉ P.past m := by
  rintro (he | ⟨i, _, hx⟩)
  · exact R.opposite_ne_start he
  · obtain ⟨s, he⟩ := P.off i _ hx R.opposite_mem
    exact R.opposite_ne_point i.isLt.le s he

lemma join_fresh (i : Fin m) (x : V) (hx : x ∈ (P.walk i).support) : x ∉ P.past i.val := by
  rintro (rfl | ⟨j, hj, hjx⟩)
  · obtain ⟨s, he⟩ := P.off i _ hx C.start_mem_support
    exact R.point_ne_start i.isLt.le s he.symm
  · exact hj.ne (congrArg Fin.val (P.disjoint j i x hjx hx))

lemma front {k : ℕ} (hk : k ≤ m) : Front G a (point C k) (P.past k) := by
  induction k with
  | zero => rw [P.past_zero]; exact Front.start R.start_adj
  | succ k ih =>
    rw [P.past_succ hk]
    refine (ih (by omega)).advance _ (P.simple _) (P.join_fresh R _) (R.step_adj hk) ?_
    intro t
    have h := P.point_fresh R hk t
    rwa [P.past_succ hk, Set.mem_union, not_or] at h

/-- For any even cycle and the specified disjoint joins, construct both
states on a common vertex set. -/
theorem make :
    ∃ W : CycleSwitch G, W.a = a ∧
      W.vertices = insert (opposite C m)
        (insert (point C m false) (insert (point C m true) (P.past m))) := by
  have hb : point C m false ≠ point C m true := by
    intro he
    exact Bool.false_ne_true (R.point_inj le_rfl le_rfl he).2
  exact (P.front R le_rfl).finish hb (P.point_fresh R le_rfl) (P.opposite_fresh R)
    (.inl rfl) R.last_adj

end Joins

end Chvatal.MakeSwitch
