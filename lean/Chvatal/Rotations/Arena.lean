import Chvatal.Rotations.Loss
import Chvatal.Rotations.Support

/-!
# The geometric requirements on rotations

The allowed triples record the time, the current position and the set of
earlier positions. The graph argument may retain additional information
about a witness inside this predicate.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V P W E : Type*} [DecidableEq V] [DecidableEq P]
  {H : SimpleGraph V} {A : Set V} {T Z F : Finset V}
  {block : V → P} {N K : ℕ}

structure Arena (H : SimpleGraph V) (A : Set V) (T Z F : Finset V)
    (block : V → P) (K N : ℕ) where
  cuts : Finset (V × V)
  out : Bound cuts Prod.fst 2
  into : Bound cuts Prod.snd 2
  close : Finset (P × P)
  near : Neighbors close
  size : ∀ p, (block ⁻¹' {p}).ncard ≤ K
  allowed : ℕ → V → Set V → Prop
  start : ∀ v ∈ T, allowed 0 v ∅
  confined : ∀ i, i ≤ N → ∀ v U, allowed i v U → v ∈ F
  common : ∀ i, i < N → ∀ v w, H.Adj v w → ∀ U B,
    allowed i v U → allowed i w B → Level.Close close block U B v w
  extend : ∀ i, i < N → ∀ v U, allowed i v U → ∀ x ∈ A, H.Adj v x →
    Clear cuts Z x (insert v U) → ∃ z, (x,z) ∈ cuts ∧ allowed (i+1) z (insert v U)

namespace Arena

variable (D : Arena H A T Z F block K N) {i : ℕ}
    {L : Level V W} {J : Finset E} {f g : E → V}

def Realizes (D : Arena H A T Z F block K N) (i : ℕ) (L : Level V W) :=
  ∀ v, ∀ w ∈ L.bin v, D.allowed i v (L.past w)

variable [DecidableEq E] [DecidableEq W]

lemma choose (hi : i < N) (h : D.Realizes i L)
    (ha : ∀ e ∈ J, g e ∈ A ∧ H.Adj (f e) (g e))
    {S : Finset (E × W)}
    (hs : S ⊆ good (L.tickets J f) (fun a ↦ g a.1) (L.record f) D.cuts Z)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ z : E × W → V, (∀ a ∈ S, (g a.1,z a) ∈ D.cuts) ∧
      D.Realizes (i+1) (L.advance f hα S z) := by
  have hx (a : E × W) : ∃ v, a ∈ S →
      (g a.1,v) ∈ D.cuts ∧ D.allowed (i+1) v (L.record f a) := by
    by_cases hmem : a ∈ S
    · obtain ⟨ht,hc⟩ := mem_filter.mp (hs hmem)
      obtain ⟨he,hw⟩ := (L.mem_tickets J f).mp ht
      obtain ⟨v,hv⟩ := D.extend i hi _ _ (h _ _ hw) _ (ha _ he).1 (ha _ he).2 hc
      exact ⟨v,fun _ ↦ hv⟩
    · exact ⟨g a.1,fun hh ↦ (hmem hh).elim⟩
  choose z hz using hx
  refine ⟨z,fun a ha ↦ (hz a ha).1,?_⟩
  intro v a ha
  obtain ⟨has,rfl⟩ := mem_filter.mp ha
  exact (hz a has).2

end Arena
end Chvatal.Rotations
