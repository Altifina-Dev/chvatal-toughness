import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The asymmetric Lovász local lemma

We prove the probability inequality first, allowing any finitely additive
probability on all sets. The dependency hypothesis asks only for an upper
bound against simultaneous avoidance of nonneighbors. Independent variables
supply equality in the product construction.
-/

namespace Chvatal.LocalLemma

variable {Ω I : Type*}

/-- A probability on all subsets, with additivity expressed by splitting
one event according to whether another occurs. -/
structure Law (Ω : Type*) where
  prob : Set Ω → ℝ
  univ : prob Set.univ = 1
  nonneg : ∀ A, 0 ≤ prob A
  split : ∀ A B, prob (A \ B) = prob A - prob (A ∩ B)

theorem Law.empty (P : Law Ω) : P.prob ∅ = 0 := by
  simpa using P.split Set.univ Set.univ

theorem Law.mono (P : Law Ω) {A B : Set Ω} (h : A ⊆ B) : P.prob A ≤ P.prob B := by
  have hn := P.nonneg (B \ A)
  rw [P.split, Set.inter_eq_self_of_subset_right h] at hn
  exact sub_nonneg.mp hn

theorem Law.nonempty_of_pos (P : Law Ω) {A : Set Ω} (h : 0 < P.prob A) : A.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn, P.empty] at h
  exact lt_irrefl _ h

/-- Outcomes for which none of the indexed bad events occurs. -/
def avoid (bad : I → Set Ω) (T : Finset I) : Set Ω :=
  {ω | ∀ i ∈ T, ω ∉ bad i}

theorem avoid_anti (bad : I → Set Ω) {S T : Finset I} (h : S ⊆ T) :
    avoid bad T ⊆ avoid bad S :=
  fun _ hω i hi => hω i (h hi)

@[simp] theorem avoid_empty (bad : I → Set Ω) : avoid bad ∅ = Set.univ := by
  ext ω
  simp [avoid]

theorem avoid_insert [DecidableEq I] (bad : I → Set Ω) (i : I) (T : Finset I) :
    avoid bad (insert i T) = avoid bad T \ bad i := by
  ext ω
  simp [avoid, and_comm]

/-- Every event has probability no greater than its original probability
after excluding an arbitrary collection of its nonneighbors. We multiply
through by the conditioning probability, which may be zero. -/
def Dependency (P : Law Ω) (bad : I → Set Ω) (near : I → Finset I) : Prop :=
  ∀ i T, i ∉ T → Disjoint T (near i) →
    P.prob (avoid bad T ∩ bad i) ≤ P.prob (bad i) * P.prob (avoid bad T)

variable {P : Law Ω} {bad : I → Set Ω} {near : I → Finset I} {x : I → ℝ}

/-- Chain the one-event inequalities, with no division by a probability. -/
private theorem chain [DecidableEq I] {p : Finset I → ℝ} {S : Finset I}
    (hx : ∀ i, x i < 1)
    (step : ∀ T ⊂ S, ∀ i ∉ T, (1 - x i) * p T ≤ p (insert i T))
    (A B : Finset I) (hd : Disjoint A B) (hs : A ∪ B ⊆ S) :
    (∏ i ∈ B, (1 - x i)) * p A ≤ p (A ∪ B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [Finset.union_insert] at hs ⊢
    rw [Finset.prod_insert hi, mul_assoc]
    have hn : i ∉ A ∪ B := by
      exact fun h => (Finset.mem_union.mp h).elim
        (fun ha => Finset.disjoint_left.mp hd ha (Finset.mem_insert_self _ _)) hi
    have hu : A ∪ B ⊆ S := (Finset.subset_insert _ _).trans hs
    have hlt : A ∪ B ⊂ S :=
      (Finset.ssubset_iff_of_subset hu).mpr ⟨i, hs (Finset.mem_insert_self _ _), hn⟩
    exact (mul_le_mul_of_nonneg_left (ih (hd.mono_right (Finset.subset_insert _ _)) hu)
      (sub_nonneg.mpr (hx i).le)).trans (step _ hlt i hn)

/-- Conditional avoidance of one event, proved by strong induction on the
number of previously excluded events. First keep only the nonneighbors,
then charge the neighbors using the induction hypothesis. -/
theorem one_more [DecidableEq I] (hind : Dependency P bad near)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, P.prob (bad i) ≤ x i * ∏ j ∈ near i, (1 - x j)) (S : Finset I) :
    ∀ i ∉ S, (1 - x i) * P.prob (avoid bad S) ≤ P.prob (avoid bad (insert i S)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i hi
    let A := S \ near i
    let B := S ∩ near i
    have hu : A ∪ B = S := Finset.sdiff_union_inter S (near i)
    have hA : A ⊆ S := Finset.sdiff_subset
    have hB : B ⊆ near i := Finset.inter_subset_right
    have hstep := chain (p := fun T => P.prob (avoid bad T)) hx' ih A B
      (Finset.disjoint_sdiff_inter _ _) hu.subset
    rw [hu] at hstep
    have hprod : (∏ j ∈ near i, (1 - x j)) ≤ ∏ j ∈ B, (1 - x j) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hB (fun j _ => sub_nonneg.mpr (hx' j).le)
        (fun j _ _ => sub_le_self _ (hx j))
    have hc : P.prob (avoid bad S ∩ bad i) ≤ x i * P.prob (avoid bad S) := by
      calc
        _ ≤ P.prob (avoid bad A ∩ bad i) :=
          P.mono (fun _ h => ⟨avoid_anti bad hA h.1, h.2⟩)
        _ ≤ P.prob (bad i) * P.prob (avoid bad A) :=
          hind i A (fun h => hi (hA h)) Finset.disjoint_sdiff.symm
        _ ≤ (x i * ∏ j ∈ B, (1 - x j)) * P.prob (avoid bad A) :=
          mul_le_mul_of_nonneg_right
            ((hb i).trans (mul_le_mul_of_nonneg_left hprod (hx i))) (P.nonneg _)
        _ ≤ x i * P.prob (avoid bad S) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hstep (hx i)
    rw [avoid_insert, P.split, sub_mul, one_mul]
    exact sub_le_sub_left hc _

/-- The probability of avoiding all the events in any finite family is
at least the product of their complementary values. -/
theorem avoidance_bound (hind : Dependency P bad near)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, P.prob (bad i) ≤ x i * ∏ j ∈ near i, (1 - x j)) (S : Finset I) :
    (∏ i ∈ S, (1 - x i)) ≤ P.prob (avoid bad S) := by
  classical
  have h := chain (S := S) (p := fun T => P.prob (avoid bad T)) hx'
    (fun T _ => one_more hind hx hx' hb T) ∅ S (by simp) (by simp)
  simpa [P.univ] using h

/-- Lovász local lemma, asymmetric form. Zero values are also permitted. -/
theorem asymmetric [Fintype I] (hind : Dependency P bad near)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, P.prob (bad i) ≤ x i * ∏ j ∈ near i, (1 - x j)) :
    0 < P.prob (avoid bad Finset.univ) :=
  lt_of_lt_of_le (Finset.prod_pos fun i _ => sub_pos.mpr (hx' i))
    (avoidance_bound hind hx hx' hb Finset.univ)

end Chvatal.LocalLemma
