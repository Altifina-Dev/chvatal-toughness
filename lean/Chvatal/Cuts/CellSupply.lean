import Chvatal.Cuts.LargeCells
import Chvatal.Cuts.Control

/-! # Edge supply on sets of marks -/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {V X : Type*} [Finite V] [Finite X] {G : SimpleGraph V} {cell : V → X}
    {B b f q r P : ℕ} {h c : ℝ} {Y : Set V}

structure CellSupply (G : SimpleGraph V) (cell : V → X) (r P : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  one : 1 ≤ P
  size : 100*t ≤ P
  expand : ∀ Y : Set V, Small G cell r Y → 100*t*Y.ncard ≤ (neighbors G Y \ Y).ncard

theorem cell_supply (s : Sizes cell b B) (hg : Power G (1/4) c)
    (hi : LocalIndependence G f (b^20)) (hf : 0 < f)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hq : (1+100*h)*(2*f) ≤ q) (hb : 2*B ≤ b)
    (hh : 0 < h) (hc : 100*h*(2*B)*(1+2*B*|c|) ≤ b)
    (hp : 100*h ≤ P) (hr : 0 < r) :
    CellSupply G cell r P (rate h (7/8) r) := by
  have ht : rate h (7/8) r ≤ h :=
    div_le_self hh.le (Real.one_le_rpow (by exact_mod_cast hr) (by norm_num))
  have hp' : 0 < (P:ℝ) := lt_of_lt_of_le (by positivity) hp
  refine ⟨by unfold rate; positivity,Nat.cast_pos.mp hp',by linarith,?_⟩
  intro Y hy
  rcases le_total (b^16) r with hl|hl
  · exact large_cells s hg hh hc hl hy
  have hb' := s.pos
  have ht' : 2*B*b*r ≤ b^20 := calc
    _ ≤ b*b*b^16 := by gcongr
    _ = b^18 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hb' (by decide)
  have he := local_expansion hi hex Y (fun C ↦ (s.component hy C).1.trans ht')
  have he' : (q:ℝ)*Y.ncard ≤ 2*f*(((neighbors G Y \ Y).ncard : ℝ)+Y.ncard) := by
    exact_mod_cast he
  have hs := (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg Y.ncard)).trans he'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(f:ℝ))
  have h₁ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2:ℝ)*f*Y.ncard)
  linarith

noncomputable def slots (P l : ℕ) := l / (8*P)

omit [Finite X] in
theorem cell_allocation {I : Type*} [Finite I] {U : I → Set X} {M : ℕ} {t : ℝ}
    (hs : CellSupply G cell r P t)
    (hw : ∀ i, Weak G cell r (slots P (demand t (cell ⁻¹' U i))) (U i))
    (hm : ∀ x, {i | x ∈ U i}.ncard ≤ M) :
    Nonempty (Outside.Selection G (fun i ↦ cell ⁻¹' U i)
      (fun i ↦ demand t (cell ⁻¹' U i)) P (P*M)) := by
  choose C _ hc he using hw
  have hd : Outside.Data G (fun i ↦ cell ⁻¹' U i) C
      (fun i ↦ demand t (cell ⁻¹' U i)) P t := by
    refine ⟨hs.pos,hs.one,hs.size,?_,?_,?_⟩
    · exact fun i ↦ Nat.floor_le (mul_nonneg hs.pos.le (Nat.cast_nonneg _))
    · intro i
      apply (Nat.mul_le_mul_left _ (hc i)).trans
      rw [← mul_assoc, Nat.mul_comm P 2]
      apply le_trans (Nat.mul_le_mul_right _ (show 2*P ≤ 8*P by omega))
      exact (Nat.mul_div_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
    · exact fun Y hp ↦ hs.expand Y (small_of_pieces he hp)
  exact Outside.assign hd (fun v ↦ hm (cell v))

end Chvatal.Cuts
