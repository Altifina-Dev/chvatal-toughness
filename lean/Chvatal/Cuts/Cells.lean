import Chvatal.Cuts.Events
import Chvatal.Cuts.Ready

/-!
# The cells assertion of the cut lemma

The threshold on q/f is chosen before c and the sampling probability.
Each test is the failure of a matching. Its variables are precisely the
two ends of each edge in the matching.
-/

namespace Chvatal.Cuts

open Finset Filter Join.Sample LocalLemma
open scoped Classical

universe u v

theorem cell_tests {B : ℕ} (hB : 0 < B) (Δ : ℕ) :
    ∃ (Q D : ℝ), 0 < Q ∧ 0 < D ∧ ∀ (c : ℝ) {κ : ℝ}, 0 < κ →
      ∀ N : ℕ, 1 ≤ N → ∀ᶠ b : ℕ in atTop, ∀ {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1),
      κ ≤ p^2*(b:ℝ)^(1/5:ℝ) →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {X : Type v} [Finite X]
        {G : SimpleGraph V} {T : SimpleGraph X} {cell : V → X} {q f : ℕ},
      T.Connected → (∀ x, (T.neighborSet x).ncard ≤ Δ) → Sizes cell b B →
      Power G (1/4) c → LocalIndependence G f (b^20) → 0 < f →
      (∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard) →
      Q*f ≤ q →
      ∃ W : Tests V, Bundle ⌊D*b⌋₊ (Join.Sample.rate p/4) W ∧
        (∀ M ∈ W, ∀ e ∈ M, G.Adj e.1 e.2) ∧ Events hp hp' b N W ∧
        ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
          (∀ M ∈ W, p^2/2 * M.card ≤ ((retain M A).card:ℝ)) → Power H 0 (1/4) := by
  obtain ⟨P,J,h,D,z⟩ := target Δ hB
  have hh := z.height
  refine ⟨(1+100*h)*2,D,by positivity,z.cutoff,?_⟩
  intro c κ hκ N hN
  filter_upwards [z.ready hB hκ c,tail hκ z.cutoff N hN] with b hready ht
  intro p hp hp' hl V _ _ X _ G T cell q f hT hdeg hs hg hi hf hex hq
  have hq' : (1+100*h)*(2*f) ≤ q := by rwa [← mul_assoc]
  have hk : (↑⌊D*b⌋₊ : ℝ) ≤ D*b := Nat.floor_le (mul_nonneg z.cutoff.le (Nat.cast_nonneg _))
  obtain ⟨W,hw,he,hp₀⟩ :=
    cell_transfer (hready p hp hp' hl) hT hdeg hs hg hi hf hex hq' hk
  rw [show 2*(p^2/800000) = Join.Sample.rate p/4 by unfold Join.Sample.rate; ring] at hw
  exact ⟨W,hw,he,events hp hp' hw (ht p hp hp' hl),hp₀⟩

/-- Select the marks and keep all the represented edges. -/
theorem exists_selection {V X : Type*} [Fintype V] [DecidableEq V] [Finite X]
    {p : ℝ} {hp : 0 < p} {hp' : p ≤ 1} {b N : ℕ} {W : Tests V}
    {G : SimpleGraph V} {T : SimpleGraph X} {cell : V → X} (he : Events hp hp' b N W)
    (ht : ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
      (∀ M ∈ W, p^2/2 * M.card ≤ ((retain M A).card:ℝ)) → Power H 0 (1/4)) :
    ∃ A : Finset V, ∀ H : SimpleGraph X, T ≤ H → Represents G H cell A → Tough H 2 := by
  obtain ⟨u,hu⟩ := (coins V hp hp').law.nonempty_of_pos he.positive
  refine ⟨selected univ u,fun H hle hrep ↦ (ht _ _ hle hrep ?_).tough⟩
  intro M hm
  exact le_of_not_gt (hu ⟨M,hm⟩ (mem_univ _))

end Chvatal.Cuts
