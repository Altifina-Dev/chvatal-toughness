import Chvatal.Strands.Targets
import Chvatal.Strands.Chain

/-!
# Balls for the strands

Use the thinned graph for the quota tests, and then add the strand
edges. This enlarges every closed one-step neighborhood by at most two
vertices.
-/

noncomputable section

namespace Chvatal.Strands.Routing

open SimpleGraph Finset LocalHall
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {A W : Set V} {t M u : ℕ}
    (R : Routing F A W t M)

def enlarged (B : SimpleGraph V) : Cells.Access V where
  step x := R.metric.step x ∪ (B.neighborSet x).toFinset
  refl x := mem_union_left _ (R.metric.refl x)
  symm x y h := by
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (R.metric.symm x y h)
    · exact mem_union_right _ (Set.mem_toFinset.mpr (Adj.symm (Set.mem_toFinset.mp h)))

lemma step_size {B : SimpleGraph V} (h : Linear B) (v) :
    (((R.enlarged B).step v).card : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) + 1 := by
  change ((R.metric.step v ∪ (B.neighborSet v).toFinset).card : ℝ) ≤ _
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add, ← Set.ncard_eq_toFinset_card']
  have hb : ((B.neighborSet v).ncard : ℝ) ≤ 2 := by exact_mod_cast h v
  linarith [R.small v]

lemma enlarged_ball (ht : PivotScale t) {B : SimpleGraph V} (h : Linear B)
    {r n : ℕ} (size : ((t : ℝ) ^ (1.002 : ℝ)) ^ r ≤ n) (x : V) :
    (MakeSwitch.ball (R.graph ⊔ B) x r).ncard ≤ n := by
  have he (u v) (e : (R.graph ⊔ B).Adj u v) : v ∈ (R.enlarged B).step u := by
    rcases e with e | e
    · exact mem_union_left _ (R.step e)
    · exact mem_union_right _ (Set.mem_toFinset.mpr e)
  refine (Set.ncard_le_ncard (in_ball (R.enlarged B) he x r)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Nat.cast_le.mp (((R.enlarged B).volume (by positivity)
    (fun z ↦ (R.step_size h z).trans ht.step) x r).trans size)

def test (u : ℕ) (x : V) : Set V :=
  A ∩ ↑(R.metric.ball x (pivotRadius t u + 2 * rotationDepth t u))

def tests (u : ℕ) := Set.range (R.test u)

lemma test_bound (ht : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ Cells.ell t u) (x) :
    (R.metric.ball x (pivotRadius t u + 2 * rotationDepth t u)).card ≤ u := by
  have hd (v) : ((R.metric.step v).card : ℝ) ≤ (t : ℝ) ^ (1.002 : ℝ) :=
    le_trans (R.small v) (by linarith [ht.step])
  exact Nat.cast_le.mp ((R.metric.volume (by positivity) hd x _).trans (pivot_volume ht hu hell))

lemma tests_small (ht : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ Cells.ell t u) :
    ∀ B ∈ R.tests u, B ⊆ A ∧ B.ncard ≤ u := by
  rintro B ⟨x, rfl⟩
  refine ⟨Set.inter_subset_left, (Set.ncard_le_ncard Set.inter_subset_right).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact R.test_bound ht hu hell x

lemma tests_few (ht : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ Cells.ell t u) (x) :
    {B | B ∈ R.tests u ∧ x ∈ B}.ncard ≤ u := by
  let L : Set V := ↑(R.metric.ball x (pivotRadius t u + 2 * rotationDepth t u))
  have hs : {B | B ∈ R.tests u ∧ x ∈ B} ⊆ R.test u '' L := by
    rintro B ⟨⟨z, rfl⟩, hx⟩
    exact ⟨z, R.metric.symmetric hx.2, rfl⟩
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans ?_)
  rw [show L.ncard = _ from Set.ncard_coe_finset _]
  exact R.test_bound ht hu hell x

end Chvatal.Strands.Routing
