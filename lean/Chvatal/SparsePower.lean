import Chvatal.Join.Choice
import Chvatal.Cuts.LeafTransfer

/-! # Sparse choice with the uniform component bound -/

namespace Chvatal.Join.Sample

open Finset ShortTrees
open scoped Classical

universe u v w

variable {p : ℝ}

theorem sparse_power (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ c : ℝ, ∃ c' : ℝ, 0 < c' ∧
      ∀ f : ℕ, ℓ ≤ f → ∀ Q ρ : ℕ, 0 < Q →
      ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I]
          {B : Type w} [Fintype B] {Z : B → Type u}
          [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
          {G F : SimpleGraph V} {e : ∀ i, Z i ↪ V} {S : I → Finset V} {n : I → ℕ},
          Setup G F e S n ℓ f t →
          ∀ d : B → ℝ, (∀ i, d i = 3/4 ∨ d i = 1/2) →
          (∀ i, Power (G.comap (e i)) (d i) c) →
          ∃ Y : Finset V, Good G e Y Q ρ ∧ ListBounds p S n Y ∧ Powers G e Y d c' := by
  obtain ⟨ℓ,hℓ,h⟩ := sparse_choice_power.{u,v,w} hp hp'
  exact ⟨ℓ,hℓ,fun c ↦ h c (Cuts.leaf_transfer c)⟩

end Chvatal.Join.Sample
