import Chvatal.Rotations.Escape
import Chvatal.Rotations.Iterate
import Chvatal.Rotations.Tuning

/-!
# A quota theorem from the rotation geometry

The geometric task left here is to realize the arena at a blocked
state. It is enough to produce one start per three names and to
exclude at most twice as many pivots as starts.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V P S M B : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {β γ : ℝ} {t u k K N f : ℕ} {G H : SimpleGraph V} {A : Set V}
    {X : System S B V M} {F : Finset (Finset V)} {s : S}
    {L : Finset M} {Q : Finset B} {W T Z : Finset V} {block : V → P}

omit [Fintype V] [DecidableEq V] in
lemma System.Obstruction.impossible (h : X.Obstruction F k u s L Q W)
    (hk : 0 < k) (hn : 6*u^3 < 2^N)
    (ht : Q.card ≤ 3*T.card) (hc : 2^N*T.card ≤ W.card) : False := by
  have hh := h.many
  have hl : L.card ≤ Q.card := by
    have := Nat.le_mul_of_pos_left L.card hk
    omega
  have hp : 0 < T.card := by omega
  have h₁ := Nat.mul_le_mul_left (u^3) (show Q.card + L.card ≤ 6*T.card by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right hn hp
  have h₃ := hc.trans (h.small.trans h₁)
  linarith

theorem quota [Fintype B] [Nonempty S] (c : Tuning β γ t)
    (hGH : G ≤ H) (hf : 0 < f) (he : Expands H A t)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ G.neighborSet x).ncard)
    (hs : ∀ U : Finset V, U.card ≤ (1+t)*((1+2*t)^N*K) →
      ((G.induce (↑U : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * U.card)
    (hk : 0 < k) (hK : 1 ≤ K) (hn : 6*u^3 < 2^N)
    (h₁ : ∀ U ∈ F, U.card ≤ u) (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u^2)
    (geometry : ∀ s L Q W, X.Obstruction F k u s L Q W →
      ∃ (T Z : Finset V) (block : V → P), Q.card ≤ 3*T.card ∧ Z.card ≤ 2*T.card ∧
        Nonempty (Arena H A T Z W block K N)) :
    ∃ s, X.Feasible F k univ s := by
  obtain ⟨g,hg⟩ := c.lists hGH hf hd hl hs
  apply X.assign hk h₁
  · intro v
    convert h₂ v using 2
    congr!
  intro s L Q W h
  obtain ⟨T,Z,block,ht,hz,⟨D⟩⟩ := geometry s L Q W h
  exact h.impossible hk hn ht (D.capacity hK le_rfl c.rates hg he hz)

end Chvatal.Rotations
