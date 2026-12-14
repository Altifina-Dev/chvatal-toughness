import Chvatal.LocalLemma.Harris

/-!
# The local lemma for increasing tests mixed with arbitrary tests

Increasing tests pay only for arbitrary tests at their variables.
Arbitrary tests use the total sum of the values at their variables.
-/

noncomputable section

namespace Chvatal.LocalLemma

open Finset
open scoped Classical

structure Tests (J I : Type*) where
  scope : I → Finset J
  bad : I → Set (J → Bool)
  value : I → ℝ
  uses : ∀ i, Depends (bad i) (scope i)
  nonneg : ∀ i, 0 ≤ value i
  small : ∀ i, value i ≤ 1 / 2

namespace Tests

variable {J I K : Type*} (F : Tests J I) (G : Tests J K)

def join : Tests J (I ⊕ K) where
  scope := Sum.elim F.scope G.scope
  bad := Sum.elim F.bad G.bad
  value := Sum.elim F.value G.value
  uses := by rintro (i | k); exact F.uses i; exact G.uses k
  nonneg := by rintro (i | k); exact F.nonneg i; exact G.nonneg k
  small := by rintro (i | k); exact F.small i; exact G.small k

variable [Fintype I] [Fintype K] [DecidableEq J]

def charge (j : J) : ℝ := load F.scope F.value j

theorem charge_join (j : J) : (F.join G).charge j = F.charge j + G.charge j := by
  simp only [charge, load, testsAt, sum_filter, Fintype.sum_sum_type]
  rfl

variable [Fintype J] (D : ProductLaw (fun _ : J => Bool))

def Valid (b : ℝ) : Prop :=
  ∀ i, D.law.prob (F.bad i) ≤ F.value i * Real.exp (-2 * ((F.scope i).card * b))

omit [Fintype I] [Fintype K] in
theorem valid_join {b : ℝ} (hf : F.Valid D b) (hg : G.Valid D b) :
    (F.join G).Valid D b := by
  rintro (i | k)
  · exact hf i
  · exact hg k

private def near (i : I ⊕ K) : Finset (I ⊕ K) :=
  match i with
  | .inl _ => (neighbors (F.join G).scope i).filter (fun k => k.isRight = true)
  | .inr _ => neighbors (F.join G).scope i

private theorem mixed_dependency (hinc : ∀ i, Increasing (F.bad i)) :
    Dependency D.law (F.join G).bad (near F G) := by
  rintro (i | k) T hi hd
  · apply D.harris ((F.join G).uses (.inl i)) (hinc i)
    intro u v huv he hv l hl hu
    apply hv l hl
    cases l with
    | inl l => exact hinc l u v huv hu
    | inr l =>
      refine ((F.join G).uses (.inr l) u v ?_).mp hu
      intro j hj
      apply he j
      intro hj'
      exact disjoint_left.mp hd hl (mem_filter.mpr ⟨mem_neighbors.mpr
        ⟨Sum.inl_ne_inr, fun h => disjoint_left.mp h hj' hj⟩, rfl⟩)
  · exact D.dependency (F.join G).uses _ T hi hd

omit [Fintype J] in
private theorem near_le (x : I ⊕ K → ℝ) (hx : ∀ i, 0 ≤ x i) {a : ℝ}
    (ha : ∀ j, load (F.join G).scope x j ≤ a) (i : I ⊕ K) :
    ∑ k ∈ neighbors (F.join G).scope i, x k ≤ ((F.join G).scope i).card * a := by
  refine (neighbor_sum_le _ hx _).trans ?_
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul ((F.join G).scope i) _ a (fun j _ => ha j)

/-- The lopsided criterion for two families of tests. -/
theorem mixed {a b : ℝ} (hinc : ∀ i, Increasing (F.bad i))
    (hf : ∀ j, F.charge j ≤ a) (hg : ∀ j, G.charge j ≤ b)
    (hv : F.Valid D b) (hw : G.Valid D (a + b)) :
    ∃ u : J → Bool, (∀ i, u ∉ F.bad i) ∧ (∀ k, u ∉ G.bad k) := by
  let H := F.join G
  let r (i : I ⊕ K) := ((H.scope i).card : ℝ) * (if i.isRight then a + b else b)
  have hc : ∀ i, ∑ k ∈ near F G i, H.value k ≤ r i := by
    rintro (i | k)
    · let x := fun i : I ⊕ K => if i.isRight then H.value i else 0
      have hx (i) : 0 ≤ x i := by unfold x; split; exact H.nonneg _; exact le_rfl
      have hb (j) : load H.scope x j ≤ b := by
        simp only [load, testsAt, sum_filter, Fintype.sum_sum_type]
        simpa [H, x, join, charge, load, testsAt, sum_filter] using hg j
      change ∑ k ∈ (neighbors H.scope (.inl i)).filter (fun k => k.isRight = true), H.value k ≤ _
      rw [sum_filter]
      exact near_le F G x hx hb (.inl i)
    · apply near_le F G H.value H.nonneg (a := a + b) _ (.inr k)
      intro j
      change (F.join G).charge j ≤ a + b
      rw [charge_join]
      exact add_le_add (hf j) (hg j)
  have hp : 0 < D.law.prob (avoid H.bad univ) := by
    refine exponential (mixed_dependency F G D hinc) H.nonneg H.small hc ?_
    rintro (i | k)
    · exact hv i
    · exact hw k
  obtain ⟨u, hu⟩ := D.law.nonempty_of_pos hp
  exact ⟨u, fun i => hu (.inl i) (mem_univ _), fun k => hu (.inr k) (mem_univ _)⟩

end Tests

end Chvatal.LocalLemma
