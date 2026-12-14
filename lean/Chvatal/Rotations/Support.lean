import Chvatal.Rotations.Step

/-!
# Number of positions visited by histories from a small set

Each active position has at most t offers, and each pivot can give at
most two new positions. The only other contribution is the set itself.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E W : Type*} [DecidableEq V] [Fintype V] {t K : ℕ}

lemma active_send [DecidableEq E] {J : Finset E} {f : E → V}
    (h : Bound J f t) (g : E → V) (x : V → ℝ) :
    (active (send J f g x)).card ≤ t * (active x).card := by
  have he : give J f g 1 x = send J f g x := by funext v; simp [give]
  simpa only [he] using
    (card_le_card (active_give J f g 1 x)).trans (h.reach_card g _)

omit [DecidableEq V] in
lemma active_mono {x y : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hh : ∀ v, x v ≤ y v) :
    active x ⊆ active y := by
  intro v hv
  obtain ⟨hu,hn⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hu,ne_of_gt ((lt_of_le_of_ne (hx v) (Ne.symm hn)).trans_le (hh v))⟩

namespace Level

omit [DecidableEq V] in
lemma including_card (L : Level V W) (U : Set V) :
    (active (L.including U)).card ≤ U.ncard + (active (L.trail U)).card := by
  have hh : active (L.including U) ⊆ U.toFinset ∪ active (L.trail U) := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_left _ (Set.mem_toFinset.mpr h)
    apply mem_union_right
    have he := active_mono (L.including_nonneg U) (L.including_le U) hx
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simpa [present,h] using (mem_filter.mp he).2⟩
  apply (card_le_card hh).trans
  apply (card_union_le _ _).trans
  rw [← Set.ncard_coe_finset U.toFinset,Set.coe_toFinset]

def Small (L : Level V W) (K B : ℕ) :=
  ∀ U : Set V, U.ncard ≤ K → (active (L.including U)).card ≤ B

variable [DecidableEq E] [DecidableEq W]
    {J : Finset E} {f g : E → V} {R : Finset (V × V)}
    {L : Level V W} {S : Finset (E × W)} {z : E × W → V} {B : ℕ} {α : ℝ}

lemma Small.step (h : L.Small K B) (hk : K ≤ B)
    (hf : Bound J f t) (hl : Bound R Prod.fst 2)
    (ha : 0 ≤ α) (hs : S ⊆ L.tickets J f) (hz : ∀ i ∈ S, (g i.1,z i) ∈ R) :
    (L.advance f ha S z).Small K ((1+2*t)*B) := by
  intro U hu
  apply (including_card _ _).trans
  rw [add_mul,one_mul,mul_assoc]
  apply Nat.add_le_add (hu.trans hk)
  apply (card_le_card (active_mono ((L.advance f ha S z).trail_nonneg U)
    (advance_trail ha hs hz U))).trans
  apply (active_send hl _ _).trans
  apply Nat.mul_le_mul_left
  apply (card_le_card (active_give _ _ _ _ _)).trans
  exact (hf.reach_card g _).trans (Nat.mul_le_mul_left _ (h U hu))

end Level
end Chvatal.Rotations
