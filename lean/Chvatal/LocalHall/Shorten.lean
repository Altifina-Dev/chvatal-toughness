import Chvatal.LocalHall.OpeningDraw

/-!
# Opening and shortening an assigned cover

A sample at density u to the power −0.46 cuts the paths and cycles
at vertices. Each component of the result has fewer vertices than
the lower bound on the size of a cycle of the original cover. The
additional names use at most half the end quota of each test.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Filter Strands Covers Finset
open scoped Classical

universe v

theorem opening : ∀ᶠ u : ℕ in atTop, Opening.{v} u := by
  filter_upwards [opening_scale] with u hu
  obtain ⟨r,p,sc⟩ := hu
  intro V N _ _ _ _ H G P d tests n hp hg hm hd hs hc hf ht ht'
  have hl : Linear G := by
    intro x
    have := (hd x).2
    have := hc x
    omega
  obtain ⟨S,hit,hquota⟩ := opening_draw sc hl ht ht'
  let W := broken G P S
  have hw : W ≤ G := broken_sub _ _ _
  have small (x) : {y | W.Reachable x y}.ncard ≤ ⌈Real.sqrt u⌉₊ - 1 :=
    (broken_size hl hm S hit x).trans sc.small
  have ha := safe_small (hs.anti hw) small
  have hdeg (x) : (W.neighborSet x).ncard ≤ d x := by
    have := hc x
    exact (Set.ncard_le_ncard (fun _ h => hw h)).trans
      ((Nat.le_add_right _ _).trans_eq this)
  refine ⟨NewNames W d, inferInstance, inferInstance, position W d, W,
    positioned (hw.trans hg) (broken_prescribed hp S) ha hdeg, ?_, fun x => ?_⟩
  · intro X hX
    have hh := count_broken (S := S) n hl (fun x => (hd x).2) hc X P
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have h₁ := (Nat.cast_le.mpr (hf X hX)).trans (Nat.floor_le (by positivity))
    have h₂ := (mul_le_mul_of_nonneg_left (hquota X hX) (by norm_num : (0 : ℝ) ≤ 8)).trans sc.quota
    linarith
  · have := small x
    omega

end Chvatal.LocalHall
