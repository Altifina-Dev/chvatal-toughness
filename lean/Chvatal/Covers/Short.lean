import Chvatal.Covers.Geometry
import Chvatal.Covers.Initial
import Chvatal.Rotations.Quota
import Chvatal.LocalHall.Opening

/-! # The short cover lemma with explicit finite inequalities -/

namespace Chvatal.Covers

open Finset SimpleGraph LocalHall
open scoped Classical

universe v

variable {β γ : ℝ} {t f u M n : ℕ}

lemma in_occupants {S N V M : Type*} [Fintype N] (X : Rotations.System S N V M)
    (s : S) (U : Finset V) (i : N) (hi : X.pos s i ∈ U) :
    i ∈ X.occupants univ s U := mem_filter.mpr ⟨mem_univ _,hi⟩

set_option maxHeartbeats 800000 in
theorem finite_quota (c : Rotations.Tuning β γ t) (hf : 0 < f)
    (ho : Opening.{v} u) (ha : 1 ≤ ⌈Real.sqrt u⌉₊ - 1)
    (hk : 0 < ⌊(u : ℝ) ^ (0.55 : ℝ) / 2⌋₊) (hn : 6*u^3 < 2^n)
    (hs : 6*((n+1)*4)*((⌈Real.sqrt u⌉₊ - 1+2+1)*2) ≤ ⌊(u : ℝ) ^ (0.55 : ℝ) / 2⌋₊)
    (hm : (1+t)*((1+2*t)^n * ((2*(⌈Real.sqrt u⌉₊ - 1+2))*2)) ≤ M) :
    ShortQuota.{v} β γ t f u M := by
  intro V _ _ F H P A d tests hF hP hmatch hmiss hd hd' _ he hdeg hl hdens h₁ h₂
  let T : Setup V := ⟨H,P,d,⌈Real.sqrt u⌉₊ - 1,fun v ↦ (hd v).2⟩
  obtain ⟨G,hG⟩ := best_exists T hP hmatch (fun v ↦ (hd v).1)
  obtain ⟨N,inst,hs'⟩ := hG.named
  let : Fintype N := inst
  let : Nonempty (State T N) := hs'
  have hK : 1 ≤ width T * 2 := by unfold width; omega
  obtain ⟨s,hq⟩ := Rotations.quota (X := system T N ((n+1)*4)) (P := V)
    c hF hf he hdeg hl (fun X hX ↦ hdens X (hX.trans hm)) hk hK hn h₁ h₂
    (fun _ _ _ _ h ↦ geometry ha hd' hmiss hs h)
  apply ho tests s.pos s.best.keep s.best.sub hmatch hd s.best.safe s.count _ h₁ h₂
  intro X hx
  apply le_trans _ (hq X hx)
  apply card_le_card
  intro i hi
  exact in_occupants _ _ _ _ (mem_filter.mp hi).2

end Chvatal.Covers
