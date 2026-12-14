import Chvatal.Strands.Plan
import Chvatal.Strands.Paths
import Chvatal.Strands.Positions
import Chvatal.Strands.Scale

/-!
# Activation from the short-cover theorem

Use the empty-matching instance on the set A, with tests chosen only
after thinning. The resulting plan works for every possible contact.
The method Plan.simultaneous realizes all changes on disjoint strands.
The methods Plan.positions and Plan.matched pass the choices to the
collector and recover the resulting forest and matching.
-/

noncomputable section

namespace Chvatal.Strands

open SimpleGraph Filter Cells

variable {V : Type*}

def TestCovers (G : SimpleGraph V) (A : Set V) (u : ℕ) : Prop :=
  ∀ tests : Set (Set V), (∀ B ∈ tests, B ⊆ A ∧ B.ncard ≤ u) →
    (∀ x, {B | B ∈ tests ∧ x ∈ B}.ncard ≤ u^2) →
    ∃ H, ShortCover G A tests (quotaLength u) ⌊(u : ℝ) ^ (0.55 : ℝ)⌋₊ H

abbrev Prepared (G F : SimpleGraph V) (A W : Set V) (t m : ℕ) :=
  Plan G F A W (strandLength m) t (moduleScale m)
    (rounds t (moduleScale m)) (leafCount t (moduleScale m))

theorem prepare {β : ℝ} (hb : 0 < β) :
    ∀ᶠ t : ℕ in atTop, 1 < t ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ ≤ γ₀ →
    ∀ᶠ m : ℕ in atTop, quotaSize m ≤ m ∧
      (moduleScale m : ℝ) ^ (0.09 : ℝ) ≤ leafCount t (moduleScale m) ∧
      ∀ {V : Type*} [Fintype V] {G F : SimpleGraph V} {A W : Set V} {f : ℕ},
      F ≤ G → Disjoint A W → 0 < f → (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ v, β * (f : ℝ) ≤ (A ∩ F.neighborSet v).ncard) →
      (∀ v, β * (f : ℝ) ≤ (W ∩ F.neighborSet v).ncard) →
      (∀ X : Set V, X.ncard ≤ m → ((F.induce X).edgeSet.ncard : ℝ) ≤ γ * f * X.ncard) →
      TestCovers G A (quotaSize m) → Nonempty (Prepared G F A W t m) := by
  obtain ⟨t₀, ht₀⟩ := Thinning.thin hb
  filter_upwards [eventually_ge_atTop t₀, spacing] with t ht h
  obtain ⟨γ₀, hγ₀, thin⟩ := ht₀ t ht
  refine ⟨h.scale.large, γ₀, hγ₀, ?_⟩
  intro γ hγ
  filter_upwards [h.eventually] with m hm
  obtain ⟨hu, hl, bounds⟩ := hm
  refine ⟨hu, bounds.leaves, ?_⟩
  intro V _ G F A W f sub apart hf deg ha hw sparse covers
  classical
  obtain ⟨a, a₀⟩ := thin γ hγ F (targets A W) f m (by simp) hf deg
    (by intro v i; cases i; exact ha v; exact hw v)
    (fun X hX ↦ by
      simpa only [Set.ncard_coe_finset] using sparse (↑X : Set V) (by simpa using hX))
  obtain ⟨R⟩ := Routing.of_selected h.scale.large h.buffer a₀
  have large := bounds.order
  have hs : 1 ≤ quotaSize m := by omega
  obtain ⟨H, cov⟩ := covers (R.tests (quotaSize m))
    (R.tests_small h.scale hs bounds.logarithm)
    (fun x ↦ (R.tests_few h.scale hs bounds.logarithm x).trans (Nat.le_self_pow (by decide) _))
  have pos : 0 < quotaLength (quotaSize m) := by
    have hc : 0 < ⌈Real.sqrt (quotaSize m : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact Nat.mul_pos (by decide) hc
  have short : ShortCover G A (R.tests (quotaSize m)) (strandLength m)
      ⌊(quotaSize m : ℝ) ^ (0.55 : ℝ)⌋₊ H :=
    { cov with size := fun v hv ↦ (cov.size v hv).trans (Nat.add_le_add_right hl 1) }
  exact R.plan bounds sub apart (pos.trans_le hl) (Nat.floor_le (by positivity)) short

end Chvatal.Strands
