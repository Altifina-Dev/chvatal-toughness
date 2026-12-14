import Chvatal.Cuts.Control

/-! # The uniform family in the leaves case of the cut lemma -/

namespace Chvatal.Cuts

open Finset Join.Sample Groups
open scoped Classical

variable {V : Type*} [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    {k Δ L : ℕ} {ζ h θ D d c : ℝ}

noncomputable def loss (Δ : ℕ) (D h θ : ℝ) :=
  coefficient Δ 1 (2*D/h) (2/(h*θ)) / (1 - 2^(-(1/8):ℝ))

lemma loss_pos (hh : 0 < h) (hd : 1 ≤ D) (hθ : 0 < θ) (Δ : ℕ) :
    0 < loss Δ D h θ := by
  have he : (2:ℝ)^(-(1/8):ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hD : 0 < D := by linarith
  unfold loss coefficient
  exact div_pos (by positivity) (by linarith)

theorem all_scales (ht : T.Connected) (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ)
    (hg : Power G d c) (hd : 1/4 ≤ d) (hd' : d ≤ 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hz : 0 < ζ) (hh : 0 < h) (hh' : 200*h*(1+2*|c|) ≤ 1)
    (hl : 1 ≤ L) (hl' : 2/θ * 12 ≤ L) (hD : 1 ≤ D) (hk : k ≤ D)
    (hD' : Real.log (factor L) + 40 ≤ ζ * D) :
    ∃ W : Tests V, Bundle k ζ W ∧ (∀ M ∈ W, ∀ e ∈ M, G.Adj e.1 e.2) ∧
      ∀ (A : Finset V) (H : SimpleGraph V), T ≤ H → Preserves G H A →
        (∀ M ∈ W, θ * M.card ≤ ((retain M A).card:ℝ)) →
          Power H (d-1/4) (loss Δ D h θ) := by
  have hp (n : ℕ) : ∃ F R B, Plan G T (2^n) L (rate h (1-d) (2^n)) θ F R B :=
    plan ht (supply hg (by linarith) hd' (by positivity) hh hh') (by positivity) hθ hθ' hl'
  choose F R B p using hp
  let C (n : ℕ) := collect (F n) (B n) D (2^n)
  let _ : Finite (Finset (V × V)) := Finite.of_injective (fun s ↦ (s : Set (V × V))) Finset.coe_injective
  let W := pool (fun n ↦ pool (C n))
  have hv (M : Finset (V × V)) (hm : M ∈ W) :
      Matching M ∧ (∀ e ∈ M, G.Adj e.1 e.2) ∧ k ≤ M.card := by
    obtain ⟨n,hn⟩ := mem_pool.mp hm
    obtain ⟨a,ha⟩ := mem_pool.mp hn
    obtain ⟨ha',hm',he,hj⟩ := (p n).valid ha
    have hh'' := threshold_lower (by positivity : 0 < 2^n) ha' (by linarith : 0 ≤ D)
    exact ⟨hm',he,Nat.cast_le.mp (hk.trans (hh''.trans hj))⟩
  refine ⟨W,⟨fun M hm ↦ (hv M hm).1,fun M hm ↦ (hv M hm).2.2,?_⟩,
    fun M hm ↦ (hv M hm).2.1,?_⟩
  · intro x j
    refine pool_bound (by positivity) (fun n ↦ pool (C n)) (fun M ↦ x ∈ support M ∧ M.card = j) ?_
    intro n
    exact pool_bound (by positivity) (C n) (fun M ↦ x ∈ support M ∧ M.card = j) ((p n).charge hl hz hD' x j)
  · intro A H hle hpr hs
    have hD₀ : 0 < D := by linarith
    have ha := transfer (J := 1) (α := 2*D/h) (β := 2/(h*θ)) (d := d-1/4)
      (e := 1-d+1/8) ht hle hdeg (by decide) (by linarith) (by linarith) (by linarith)
      (by positivity) (by positivity) fun n ↦ by
        have htest (a : ℕ) (M : Finset (V × V)) (hm : M ∈ C n a) :=
          hs M (mem_pool.mpr ⟨n,mem_pool.mpr ⟨a,hm⟩⟩)
        simpa only [one_mul,Nat.cast_pow,Nat.cast_ofNat] using
          (p n).protected hh hD (by positivity) hθ hle hpr htest
    rw [show 1-d+1/8+(d-1/4-1) = -(1/8) by ring] at ha
    exact ha

end Chvatal.Cuts
