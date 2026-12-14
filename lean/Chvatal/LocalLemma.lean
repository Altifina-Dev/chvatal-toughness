import Chvatal.LocalLemma.Sampling
import Chvatal.LocalLemma.Specifications

/-!
# Lovász local lemma for independent variables

`ProductLaw.localLemma` applies directly to the joint outcome space.
`ProductLaw.observedLocalLemma` also handles a separate sample space. It
requires only that the joint masses factor and each test be determined by
the values of its indicated variables. Outcomes of probability zero need
not occur in the sample space.

The imported modules also give the symmetric criterion, the exponential
product bound, the length-based sampling rule and the prescribed-outcome
criterion used for sparse graphs.
-/

namespace Chvatal.LocalLemma

variable {Ω I J : Type*} {Y : J → Type*}

theorem Law.union_of_disjoint (P : Law Ω) {A B : Set Ω} (h : Disjoint A B) :
    P.prob (A ∪ B) = P.prob A + P.prob B := by
  have he : (A ∪ B) \ A = B := by
    ext ω
    exact ⟨fun hh => hh.1.resolve_left hh.2,
      fun hb => ⟨Or.inr hb, fun ha => Set.disjoint_left.mp h ha hb⟩⟩
  have hp := P.split (A ∪ B) A
  rw [he, Set.inter_eq_self_of_subset_right Set.subset_union_left] at hp
  linarith

namespace ProductLaw

variable [DecidableEq J] [Fintype J] [∀ j, Fintype (Y j)] (D : ProductLaw Y)
    {P : Law Ω} {X : Ω → ∀ j, Y j}

/-- Factorization of all joint masses determines the probability of every
event on the product, by finite additivity over the fibers. -/
theorem prob_preimage (hind : ∀ u, P.prob {ω | X ω = u} = ∏ j, D.mass j (u j))
    (E : Set (∀ j, Y j)) : P.prob (X ⁻¹' E) = D.law.prob E := by
  classical
  have aux (T : Finset (∀ j, Y j)) : P.prob (X ⁻¹' ↑T) = ∑ u ∈ T, D.weight u := by
    induction T using Finset.induction_on with
    | empty => simp [P.empty]
    | @insert u T hu ih =>
      have he : X ⁻¹' (↑(insert u T) : Set (∀ j, Y j)) = {ω | X ω = u} ∪ X ⁻¹' ↑T := by
        ext ω
        simp
      have hd : Disjoint {ω | X ω = u} (X ⁻¹' ↑T) := by
        refine Set.disjoint_left.mpr ?_
        intro ω hω hT
        exact hu ((show X ω = u from hω) ▸ (show X ω ∈ T from hT))
      rw [he, P.union_of_disjoint hd, hind u, ih, Finset.sum_insert hu]
      rfl
  change _ = ∑ u, if u ∈ E then D.weight u else 0
  rw [← Finset.sum_filter, ← aux]
  simp

/-- Lemma 2.1 for independent finite-valued observations on a sample space.
The conclusion includes an outcome simultaneously avoiding all events. -/
theorem observedLocalLemma [Fintype I] {bad : I → Set Ω} {scope : I → Finset J} {x : I → ℝ}
    (hind : ∀ u, P.prob {ω | X ω = u} = ∏ j, D.mass j (u j))
    (hdep : ∀ i u v, (∀ j ∈ scope i, X u j = X v j) → (u ∈ bad i ↔ v ∈ bad i))
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, P.prob (bad i) ≤ x i * ∏ k ∈ neighbors scope i, (1 - x k)) :
    0 < P.prob (avoid bad Finset.univ) ∧ ∃ ω, ∀ i, ω ∉ bad i := by
  let test (i : I) := {y : ∀ j, Y j | ∃ ω ∈ bad i, ∀ j ∈ scope i, X ω j = y j}
  have pre (i : I) : X ⁻¹' test i = bad i := by
    ext ω
    constructor
    · rintro ⟨v, hv, he⟩
      exact (hdep i v ω he).mp hv
    · exact fun h => ⟨ω, h, fun _ _ => rfl⟩
  have dep (i : I) : Depends (test i) (scope i) := by
    intro u v huv
    constructor
    · rintro ⟨ω, hω, he⟩
      exact ⟨ω, hω, fun j hj => (he j hj).trans (huv j hj)⟩
    · rintro ⟨ω, hω, he⟩
      exact ⟨ω, hω, fun j hj => (he j hj).trans (huv j hj).symm⟩
  have hp : 0 < P.prob (avoid bad Finset.univ) := by
    have he : avoid bad Finset.univ = X ⁻¹' avoid test Finset.univ := by
      ext ω
      change (∀ i ∈ Finset.univ, ω ∉ bad i) ↔ ∀ i ∈ Finset.univ, X ω ∉ test i
      simp only [← Set.mem_preimage, pre]
    rw [he, D.prob_preimage hind]
    refine D.localLemma dep hx hx' ?_
    intro i
    rw [← D.prob_preimage hind, pre]
    exact hb i
  obtain ⟨ω, hω⟩ := P.nonempty_of_pos hp
  exact ⟨hp, ω, fun i => hω i (Finset.mem_univ _)⟩

end ProductLaw

end Chvatal.LocalLemma
