import Chvatal.Cuts.Transfer

/-! # Choosing constants to obtain the coefficient one quarter -/

namespace Chvatal

open Finset
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d c C : ℝ}

theorem Power.enlarge (h : Power G d c) (hc : c ≤ C) : Power G d C := by
  intro S
  obtain ⟨B,hb,hb'⟩ := h S
  exact ⟨B,hb,hb'.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))⟩

namespace Cuts

noncomputable def gap : ℝ := 1 - 2^(-(1/16):ℝ)

lemma gap_pos : 0 < gap := by
  unfold gap
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

structure Target (B Δ P J : ℕ) (h D : ℝ) : Prop where
  height : 0 < h
  cutoff : 0 < D
  capacity : 100*h ≤ P
  merge : 0 < J
  enough : coefficient Δ J (16*P*D/h) (8*B/h) / gap ≤ 1/4

theorem target (Δ : ℕ) {B : ℕ} (hB : 0 < B) :
    ∃ (P J : ℕ) (h D : ℝ), Target B Δ P J h D := by
  have hg := gap_pos
  have hg' : gap ≤ 1 := by unfold gap; exact sub_le_self _ (by positivity)
  let h := 128*B/gap
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨P,hp⟩ := exists_nat_gt (100*h)
  have hp' : 0 < (P:ℝ) := lt_trans (by positivity) hp
  let D := gap*h/(256*P*(Δ+1:ℝ))
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨J,hj⟩ := exists_nat_gt (64*Δ/gap)
  have hj' : 0 < (J:ℝ) := lt_of_le_of_lt (by positivity) hj
  refine ⟨P,J,h,D,hh,hd,hp.le,Nat.cast_pos.mp hj',?_⟩
  have hu : 16*P*D/h*Δ ≤ gap/16 := calc
    _ ≤ 16*P*D/h*(Δ+1:ℝ) := by gcongr; linarith
    _ = _ := by unfold D; field_simp; norm_num
  have hv : 8*B/h = gap/16 := by unfold h; field_simp; norm_num
  have hw : 4*(Δ:ℝ)/J ≤ gap/16 := by
    rw [div_le_iff₀ hj']
    linarith [(div_lt_iff₀ hg).mp hj]
  have hx : (1+8*B/h)*(4*Δ/J) ≤ 2*(gap/16) :=
    mul_le_mul (by linarith) hw (by positivity) (by norm_num)
  rw [div_le_iff₀ hg]
  unfold coefficient
  linarith

end Cuts
end Chvatal
