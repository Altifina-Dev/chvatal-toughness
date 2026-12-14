import Chvatal.Rotations.Advance

/-!
# Escape by iteration

The type of witness changes with the level. It is the product of a
starting vertex with a finite sequence of labeled offers. Nothing in
the induction depends on the number of such witnesses.
-/

namespace Chvatal.Rotations.Arena

open Finset
open scoped Classical

universe u

variable {V : Type u} {P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {H : SimpleGraph V} {A : Set V} {T Z F : Finset V}
  {block : V → P} {N K t b d M : ℕ} {α ρ τ : ℝ}
  {g : Copy V t → V} (D : Arena H A T Z F block K N)

include D in
theorem capacity (hk : 1 ≤ K) (hm : (1+t)*((1+2*t)^N*K) ≤ M)
    (hr : Rates t (b+1) (d+1) α ρ τ)
    (hl : Lists H A b d M g) (he : Expands H A t)
    (hz : Z.card ≤ 2*T.card) :
    2^N * T.card ≤ F.card := by
  have grow (i : ℕ) (hi : i ≤ N) : ∃ (W : Type u) (L : Level V W),
      D.Realizes i L ∧ L.Invariant block ρ ∧ (2:ℝ)^i * T.card ≤ L.total ∧
        L.Small K ((1+2*t)^i*K) := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,one_mul]
      refine ⟨V,Level.seed T,?_,Level.seed_invariant T block ρ,(Level.seed_total T).ge,
        Level.seed_small T K⟩
      intro v a ha
      apply D.start v
      by_contra hv
      simp [Level.seed,hv] at ha
    | succ i ih =>
      have h' := Nat.le_of_succ_le hi
      obtain ⟨W,L,h,hx,hg,hs⟩ := ih h'
      have hi' : 1 ≤ (1+2*t)^i := Nat.one_le_pow _ _ (by omega)
      have hk' : K ≤ (1+2*t)^i*K := Nat.le_mul_of_pos_left K hi'
      have hm' := (Nat.mul_le_mul_left (1+t)
        (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (show 0 < 1+2*t by omega) h'))).trans hm
      have hz' : Z.card ≤ 2*L.total := by
        have h₂ : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
        have h₃ : (Z.card : ℝ) ≤ 2*T.card := by exact_mod_cast hz
        linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) T.card)]
      obtain ⟨L',h',hx',hg',hs'⟩ := D.advance hi hk hk' hm' hr hl he h hx hz' hs
      refine ⟨_,L',h',hx',?_,?_⟩
      · rw [pow_succ]
        linarith
      · rwa [pow_succ',mul_assoc]
  obtain ⟨W,L,h,hx,hg,_⟩ := grow N le_rfl
  have hc := Level.total_le F hx (fun v i hi ↦ D.confined N le_rfl _ _ (h v i hi))
  exact_mod_cast hg.trans hc

end Chvatal.Rotations.Arena
