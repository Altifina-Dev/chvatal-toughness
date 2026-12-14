import Chvatal.Cells.Complete
import Chvatal.Cells.Draw
import Chvatal.Cuts.Cells

/-!
# A 2-tough graph on the labels

Apply the cell cut theorem at the rounded minimum cell size. The
constant on q/f is chosen in terms of d alone. For any power constant
and any incidence constant the remaining requirements hold for all
sufficiently large s, independently of q and f.
-/

noncomputable section

namespace Chvatal.Cells

open Finset Filter Draw Join.Sample
open scoped Classical

variable {d s : ℕ}

theorem eventually_power {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop, x ≤ (s : ℝ) ^ a := by
  filter_upwards [Cuts.eventually_cast (x ^ a⁻¹)] with n hn
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hn ha.le
  rwa [Real.rpow_inv_rpow hx ha.ne'] at hh

def cellSize (d s : ℕ) := ⌈minSize d s⌉₊

def denom (d : ℕ) : ℝ := 3 * D₀ d

theorem denom_ge (hd : 1 < d) : 1 ≤ denom d := by
  have ht : 1 ≤ (D₀ d : ℝ) := by
    exact_mod_cast (show 1 ≤ D₀ d from Nat.mul_pos (by decide : 0 < 10 ^ 16)
      (by omega : 0 < d))
  unfold denom
  linarith

theorem cellSize_top (hd : 1 < d) : Tendsto (cellSize d) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [Cuts.eventually_cast (n * denom d)] with s hs
  have hp := zero_lt_one.trans_le (denom_ge hd)
  exact Nat.cast_le.mp (((le_div_iff₀ hp).mpr hs).trans (Nat.le_ceil _))

theorem cellSize_power (hd : 1 < d) (hs : 1 ≤ s) :
    (1 / denom d) ^ (1 / 5 : ℝ) ≤
      probability s ^ 2 * (cellSize d s : ℝ) ^ (1 / 5 : ℝ) := by
  have hp := zero_lt_one.trans_le (denom_ge hd)
  have hc : (s : ℝ) * (1 / denom d) ≤ cellSize d s := by
    rw [← mul_div_assoc, mul_one]
    exact Nat.le_ceil _
  have hs' : 0 < (s : ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hc (by norm_num)) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, probability,
    ← Real.rpow_mul_natCast hs'.le, ← Real.rpow_add hs',
    show (-0.1 : ℝ) * ((2 : ℕ) : ℝ) + 1 / 5 = 0 by norm_num, Real.rpow_zero, one_mul]

theorem cellSize_small (hd : 1 < d) (hs : 1 ≤ s) :
    cellSize d s ^ 20 ≤ s ^ 100 := by
  have hc : cellSize d s ≤ s :=
    Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (denom_ge hd))
  exact (Nat.pow_le_pow_left hc _).trans (pow_le_pow_right₀ hs (by decide))

theorem enough_tests {D : ℝ} (hd : 1 < d) (hD : 0 < D) :
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ (0.3 : ℝ) ≤ (⌊D * cellSize d s⌋₊ : ℝ) := by
  have hden := zero_lt_one.trans_le (denom_ge hd)
  filter_upwards [eventually_ge_atTop 1,
    eventually_power (show 0 ≤ 2 * denom d / D by positivity)
      (show (0 : ℝ) < 0.7 by norm_num)] with s hs hh
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hp := zero_lt_one.trans_le hs'
  have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hh)
    (Real.rpow_nonneg hp.le (0.3 : ℝ))
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hp, show (0.3 : ℝ) + 0.7 = 1 by norm_num, Real.rpow_one] at ht
  have hb : 2 * (s : ℝ) ^ (0.3 : ℝ) ≤ D * cellSize d s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (minSize d s)) hD.le)
    change _ ≤ D * (s / denom d)
    rw [← mul_div_assoc, le_div_iff₀ hden]
    linarith only [ht]
  linarith only [hb, Nat.lt_floor_add_one (D * cellSize d s),
    Real.one_le_rpow hs' (show (0 : ℝ) ≤ 0.3 by norm_num)]

theorem widen {Y : Type*} [DecidableEq Y] {k : ℕ} {p : ℝ}
    {W : Finset (Finset (Y × Y))} (hp : 0 < p) (h : Bundle k (rate p / 4) W) :
    Bundle k (rate p / 2) W := by
  refine ⟨h.good, h.long, fun v r => (h.freq v r).trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith [rate_pos hp]) (Nat.cast_nonneg _)

namespace Links

open SimpleGraph Projected

theorem screen (hd : 1 < d) :
    ∃ Q : ℝ, 4 ≤ Q ∧ ∀ (c : ℝ) (K : ℕ), ∀ᶠ s : ℕ in atTop,
    ∀ {V I X : Type*} [Fintype V] [Fintype I] [Fintype X] {F : SimpleGraph V}
      {R Z : Set V} [Nonempty R] {L : Links F R Z d} {B : I → Finset V}
      (A : L.Division s B) (G : SimpleGraph R) (f q : ℕ) (T : Finset (Projected G A.label)),
      A.SpanningLayer G T → Disjoint R Z → 0 < f → Q * f ≤ q →
      Power G (1 / 4) c →
      (∀ X : Set R, X.ncard ≤ s ^ 100 → ∀ H : SimpleGraph X, H ≤ G.induce X →
        (∀ x, (H.neighborSet x).ncard ≤ f) → 4 * H.edgeSet.ncard ≤ f * X.ncard) →
      (∀ I : Set R, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard) →
      (∀ x, ((A.charge x).card : ℝ) ≤ (s : ℝ) ^ (0.05 : ℝ)) →
      (∀ i, ((B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) →
      (∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) →
      ∀ e : X → Fin (s ^ 6) ↪ R, (∀ v, {u | ∃ j, e u j = v}.ncard ≤ K * s ^ 120) →
      ∃ U : Finset R, Tough (augmented T U) 2 ∧
        (∀ u, 2 ≤ {j | e u j ∈ U}.ncard) ∧
        ∀ i, ∑ v ∈ U, A.cost i v ≤ (s : ℝ) ^ (19.97 : ℝ) := by
  have hden := zero_lt_one.trans_le (denom_ge hd)
  have hD₀ : 0 < D₀ d := Nat.mul_pos (by decide : 0 < 10 ^ 16) (by omega : 0 < d)
  have hκ : 0 < (1 / denom d) ^ (1 / 5 : ℝ) := by positivity
  obtain ⟨Q, D, _, hD, hh⟩ := Cuts.cell_tests (show 0 < ratio d by unfold ratio; positivity)
    (201 * ratio d)
  refine ⟨max 4 Q, le_max_left _ _, ?_⟩
  intro c K
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop K, enough_tests hd hD,
    eventually_power (show (0 : ℝ) ≤ 1000000 by norm_num) (show (0 : ℝ) < 0.0001 by norm_num),
    (cellSize_top hd).eventually (hh c hκ 1 le_rfl)] with s hs hK hk hb hc
  intro V I X _ _ _ F R Z _ L B A G f q T hT hdis hf hq hg hsp hex hcost hvol hball e he
  let _ := A.nontrivial_labels
  have ht := Projected.tree T hT.1 hT.2.1
  have hdeg := fun i => (Projected.degree T i).trans (hT.2.2.1 i)
  have hi : Cuts.LocalIndependence G f (cellSize d s ^ 20) :=
    fun U hu => local_independence hf hsp _ (hu.trans (cellSize_small hd hs))
  obtain ⟨hp, hp'⟩ := probability_bounds (show 1 ≤ (s : ℝ) by exact_mod_cast hs)
  have hQ : Q * f ≤ q := (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hq
  obtain ⟨W, hw, _, _, hcut⟩ := hc hp hp' (cellSize_power hd hs) ht.connected hdeg
    (A.sizes hd hs) hg hi hf hex hQ
  obtain ⟨U, hU, hhit, hsum⟩ := A.draw hs hb hdis hcost hvol hball e he hK (widen hp hw) hk
  exact ⟨U, (hcut _ (augmented T U) le_sup_left (represents T U) hU).tough, hhit, hsum⟩

end Links

end Chvatal.Cells
