import Chvatal.LocalLemma.Specifications
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Choosing one option at a single level

The events are ordered pairs of conflicting choices from different
sets. Their probabilities need only be bounded above, so one can
keep all surviving options instead of trimming each set to half.
-/

noncomputable section

namespace Chvatal.Access

open LocalLemma Finset
open scoped Classical

variable {I A : Type*} {n k : ℕ}

lemma cover [Finite I] [Finite A] (T : Set I) (P : I → Set A)
    (ht : T.ncard ≤ n) (hp : ∀ i ∈ T, (P i).ncard ≤ k) :
    {a | ∃ i ∈ T, a ∈ P i}.ncard ≤ n * k := by
  let := Fintype.ofFinite T
  have he : {a | ∃ i ∈ T, a ∈ P i} ⊆ ⋃ i : T, P i := by
    rintro a ⟨i, hi, ha⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ha⟩
  refine (Set.ncard_le_ncard he).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
  refine (sum_le_sum (s := univ) (fun (i : T) _ ↦ hp i i.property)).trans ?_
  simpa using Nat.mul_le_mul_right k ht

namespace OneLevel

variable (D : I → Set A) (R : A → A → Prop)

/-- The set of options belonging to some part of the current level. -/
def pool : Set A := {x | ∃ i, x ∈ D i}

def tests : Set (A × A) := {p | R p.1 p.2 ∧
  ∃ i j, i ≠ j ∧ p.1 ∈ D i ∧ p.2 ∈ D j}

variable {D R}

def left (p : tests D R) := Classical.choose p.property.2

def right (p : tests D R) := Classical.choose (Classical.choose_spec p.property.2)

lemma valid (p : tests D R) : left p ≠ right p ∧ p.val.1 ∈ D (left p) ∧ p.val.2 ∈ D (right p) :=
  Classical.choose_spec (Classical.choose_spec p.property.2)

def scope (p : tests D R) : Finset I := {left p, right p}

def target (p : tests D R) (i : I) := if i = left p then p.val.1 else p.val.2

variable [Fintype A]

lemma tests_bound (symm : ∀ u v, R u v → R v u)
    (many : ∀ i, (D i).ncard ≤ n)
    (few : ∀ u, {v | v ∈ pool D ∧ R u v}.ncard ≤ k) (i : I) :
    (testsAt (scope (D := D) (R := R)) i).card ≤ n * k + n * k := by
  let P (u : A) := {p : tests D R | p.val.1 = u}
  let Q (u : A) := {p : tests D R | p.val.2 = u}
  have hp (u) : (P u).ncard ≤ k := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun p ↦ p.val.2) ?_ ?_) (few u)
    · intro p h
      exact ⟨⟨_, (valid p).2.2⟩, (show p.val.1 = u from h) ▸ p.property.1⟩
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext (Eq.trans hp (Eq.symm hq)) he)
  have hq (u) : (Q u).ncard ≤ k := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun p ↦ p.val.1) ?_ ?_) (few u)
    · intro p h
      exact ⟨⟨_, (valid p).2.1⟩, (show p.val.2 = u from h) ▸ symm _ _ p.property.1⟩
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext he (Eq.trans hp (Eq.symm hq)))
  rw [← Set.ncard_coe_finset]
  refine le_trans (Set.ncard_le_ncard ?_) ((Set.ncard_union_le _ _).trans (Nat.add_le_add
    (cover (D i) P (many i) fun u _ ↦ hp u) (cover (D i) Q (many i) fun u _ ↦ hq u)))
  intro p h
  have hmem := (mem_filter.mp h).2
  rcases mem_insert.mp hmem with he | he
  · exact .inl ⟨_, he.symm ▸ (valid p).2.1, rfl⟩
  · exact .inr ⟨_, (mem_singleton.mp he).symm ▸ (valid p).2.2, rfl⟩

def uniform (D : I → Set A) (pos : ∀ i, 0 < (D i).ncard) :
    ProductLaw (fun _ : I ↦ A) where
  mass := fun i a ↦ if a ∈ D i then 1 / ((D i).ncard : ℝ) else 0
  nonneg := by intros; split <;> positivity
  total := by
    intro i
    have h : (0 : ℝ) < (D i).ncard := by exact_mod_cast pos i
    have he : univ.filter (fun a ↦ a ∈ D i) = (D i).toFinset := by ext; simp
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
    field_simp

lemma doubled_bound (hn : 0 < n) (pos : ∀ i, 0 < (D i).ncard)
    (enough : ∀ i, n ≤ 2 * (D i).ncard) (p : tests D R) :
    (uniform D pos).doubled (scope p) (target p) ≤ 16 / (n : ℝ) ^ 2 := by
  have hm (i) : 2 * (uniform D pos).mass i (target p i) ≤ 4 / (n : ℝ) := by
    have h : (0 : ℝ) < (D i).ncard := by exact_mod_cast pos i
    have hn' : (n : ℝ) ≤ 2 * (D i).ncard := by exact_mod_cast enough i
    simp only [uniform]
    split
    · field_simp
      linarith
    · simp [show 0 ≤ 4 / (n : ℝ) by positivity]
  rw [ProductLaw.doubled, scope, prod_insert (by simpa using (valid p).1), prod_singleton]
  refine (mul_le_mul (hm _) (hm _) (mul_nonneg (by norm_num) ((uniform D pos).nonneg _ _))
    (by positivity)).trans_eq ?_
  ring

theorem choose [Fintype I] (symm : ∀ u v, R u v → R v u)
    (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hn : 0 < n) (enough : ∀ i, n ≤ 2 * (D i).ncard) (many : ∀ i, (D i).ncard ≤ n)
    (few : ∀ u, {v | v ∈ pool D ∧ R u v}.ncard ≤ k) (limit : 128 * k ≤ n) :
    ∃ f : I → A, (∀ i, f i ∈ D i) ∧ Pairwise fun i j ↦ ¬ R (f i) (f j) := by
  have pos (i) : 0 < (D i).ncard := by have := enough i; omega
  let L := uniform D pos
  have hl (i) : load (scope (D := D) (R := R))
      (fun p ↦ L.doubled (scope p) (target p)) i ≤ 1 / 4 := by
    unfold load
    refine (sum_le_sum (fun p _ ↦ doubled_bound hn pos enough p)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h := tests_bound symm many few i
    have h' : (↑(testsAt (scope (D := D) (R := R)) i).card : ℝ) ≤ n * (k : ℝ) + n * (k : ℝ) :=
      by exact_mod_cast h
    refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans ?_
    have hb : (128 : ℝ) * k ≤ n := by exact_mod_cast limit
    field_simp
    linarith
  have he (p : tests D R) : (scope p).Nonempty := ⟨left p, mem_insert_self ..⟩
  obtain ⟨f, hf, hp⟩ := L.supported_outcome (L.avoid_specifications scope target he hl)
  have hm (i) : f i ∈ D i := by
    by_contra h
    simpa [L, uniform, h] using hp i
  refine ⟨f, hm, fun i j hij hc ↦ ?_⟩
  let p : tests D R := ⟨(f i, f j), hc, i, j, hij, hm i, hm j⟩
  have hi : left p = i := by
    by_contra h
    exact Set.disjoint_left.mp (disj h) (valid p).2.1 (hm i)
  have hj : right p = j := by
    by_contra h
    exact Set.disjoint_left.mp (disj h) (valid p).2.2 (hm j)
  apply hf p (mem_univ _)
  intro k hk
  rcases mem_insert.mp hk with h | h
  · rw [h, target, ite_eq_left rfl, hi]
  · rw [mem_singleton.mp h, target, ite_eq_right (valid p).1.symm, hj]

end OneLevel

end Chvatal.Access
