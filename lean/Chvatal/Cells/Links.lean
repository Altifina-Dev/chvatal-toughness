import Chvatal.Cells.Sampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The length-two links lemma in Section 8.3

The same absolute d works for every k. Each link remembers its owner
and a distinct connector. We first sum the neighborhood bounds over
the disjoint connector parts, then use the independent trial lemma.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph Thinning Function
open scoped Classical

def D₀ (d : ℕ) := 10 ^ 16 * d

def fraction (k : ℕ) : ℝ := 1 / (240000 * k : ℝ)

def densityLimit (d k : ℕ) : ℝ :=
  threshold (10 ^ 14 * d) * fraction k / (2 * ((d : ℝ) + 1))

theorem densityLimit_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 0 < k) : 0 < densityLimit d k := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := threshold_pos (show (1 : ℝ) ≤ 10 ^ 14 * (d : ℝ) by linarith)
  unfold densityLimit fraction
  positivity

/-- Sufficiently large absolute d supports all the degree and density
rounding inequalities in the links lemma. -/
theorem link_scales :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 1 ≤ d ∧
      (D₀ d : ℝ) + 1 ≤ (d : ℝ) ^ (1.00001 : ℝ) ∧
      2 ≤ (d : ℝ) ^ (0.00001 : ℝ) := by
  let c : ℝ := 10 ^ 16 + 1
  let a : ℝ := 0.00001
  have ha : 0 < a := by norm_num [a]
  have hc : 0 ≤ c := by norm_num [c]
  obtain ⟨n, hn⟩ := exists_nat_ge (c ^ a⁻¹)
  refine ⟨max 1 n, fun d hd => ?_⟩
  obtain ⟨hd₁, hd'⟩ := max_le_iff.mp hd
  have hd₁' : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  have hdpos := zero_lt_one.trans_le hd₁'
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hc _) (hn.trans (Nat.cast_le.mpr hd')) ha.le
  rw [Real.rpow_inv_rpow hc ha.ne'] at h
  refine ⟨hd₁, ?_, (show (2 : ℝ) ≤ c by norm_num [c]).trans h⟩
  rw [show (1.00001 : ℝ) = 1 + a by norm_num [a], Real.rpow_add hdpos, Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hdpos.le)
  unfold D₀ c
  push_cast
  linarith

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {d k f s : ℕ}

theorem count_parts {I : Type*} [Fintype I] (P : I → Set V)
    (hp : Pairwise (Disjoint on P)) {a b : ℝ} (x : V)
    (h : ∀ i, a ≤ ((P i ∩ G.neighborSet x).ncard : ℝ) ∧
      ((P i ∩ G.neighborSet x).ncard : ℝ) ≤ b) :
    Fintype.card I * a ≤ (((⋃ i, P i) ∩ G.neighborSet x).ncard : ℝ) ∧
      (((⋃ i, P i) ∩ G.neighborSet x).ncard : ℝ) ≤ Fintype.card I * b := by
  have hdis : Pairwise (Disjoint on fun i => P i ∩ G.neighborSet x) := fun _ _ hij =>
    (hp hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [Set.iUnion_inter, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hdis,
    finsum_eq_sum_of_fintype, Nat.cast_sum]
  constructor
  · simpa [nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => (h i).1)
  · simpa [nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => (h i).2)

/-- Paths of length two between marks. The two conditions on d follow
from `link_scales`. The chosen d is independent of k, and the condition on s
is independent of both f and k. Only the hypotheses on edges of the factor
and the neighborhood counts are required. -/
theorem links {γ : ℝ} (hd : 1 ≤ d) (he : 2 ≤ (d : ℝ) ^ (0.00001 : ℝ))
    (hg : 0 ≤ γ) (hg' : γ ≤ densityLimit d k)
    (hf : 2 ≤ fraction k * f) (hs : (d + 1) * s ^ 10 ≤ s ^ 100)
    (hdis : Disjoint R Z) (P : Fin (10 ^ 7 * d) → Set V)
    (hp : Pairwise (Disjoint on P)) (hz : Z = ⋃ i, P i)
    (hR : ∀ z ∈ Z, fraction k * f ≤ ((R ∩ G.neighborSet z).ncard : ℝ) ∧
      ((R ∩ G.neighborSet z).ncard : ℝ) ≤ 4 * (f : ℝ) / k)
    (hP : ∀ x ∈ R, ∀ i, fraction k * f ≤ ((P i ∩ G.neighborSet x).ncard : ℝ) ∧
      ((P i ∩ G.neighborSet x).ncard : ℝ) ≤ 4 * (f : ℝ) / k)
    (hsmall : ∀ Y : Set V, Y.ncard ≤ s ^ 100 →
      ((G.induce Y).edgeSet.ncard : ℝ) ≤ γ * f * Y.ncard) :
    ∃ L : Links G R Z d,
      (∀ v, d ≤ (L.incident v).card ∧ (L.incident v).card ≤ D₀ d) ∧
      (∀ X : Finset R, X.card ≤ s ^ 10 →
        ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card) := by
  let a := fraction k * f / 2
  let b := 4 * (f : ℝ) / k
  let t := 10 ^ 7 * (d : ℝ) * b
  let B := 10 ^ 14 * (d : ℝ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := by unfold a; linarith
  have hba : b = 1920000 * a := by
    unfold b a fraction
    ring
  have hb : 0 < b := by rw [hba]; positivity
  have hB : 1 ≤ B := by unfold B; linarith
  have ht (x) (hx : x ∈ R) :
      d * b ≤ ((Z ∩ G.neighborSet x).ncard : ℝ) ∧
      ((Z ∩ G.neighborSet x).ncard : ℝ) ≤ t := by
    rw [hz]
    have h := count_parts P hp x (hP x hx)
    rw [Fintype.card_fin] at h
    push_cast at h
    refine ⟨le_trans ?_ h.1, h.2.trans_eq (by unfold t b; ring)⟩
    rw [hba]
    have h0 := mul_pos (zero_lt_one.trans_le hd') ha
    unfold a at *
    linarith
  have hdeg : d + t * (1 / a) ≤ B := by
    unfold t B
    rw [hba, mul_one_div, div_eq_iff ha.ne' |>.mpr
      (show 10 ^ 7 * (d : ℝ) * (1920000 * a) = (10 ^ 7 * d * 1920000) * a by ring)]
    linarith
  have hkd : γ * f * ((d : ℝ) + 1) * (1 / a) ≤ threshold B := by
    have hg₁ : γ * (2 * ((d : ℝ) + 1)) ≤ threshold B * fraction k :=
      (le_div_iff₀ (by positivity)).mp hg'
    rw [mul_one_div, div_le_iff₀ ha]
    unfold a
    linarith [mul_le_mul_of_nonneg_right hg₁ (Nat.cast_nonneg (α := ℝ) f)]
  obtain ⟨L, hv, hX⟩ := select_links (M := s ^ 10) hdis hb ha (by positivity : 0 ≤ γ * f)
    (fun x hx => (ht x hx).1) (fun z hz => (hR z hz).2)
    (fun z hz => (show a + 1 ≤ fraction k * f by unfold a; linarith).trans (hR z hz).1)
    (fun x hx => (ht x hx).2) hB hdeg hkd
    (fun Y hY => hsmall Y (hY.trans hs))
  refine ⟨L, fun v => ⟨(hv v).1, ?_⟩, fun X hx => ?_⟩
  · have h : ((L.incident v).card : ℝ) ≤ D₀ d := by
      refine (hv v).2.trans_eq ?_
      unfold B D₀
      push_cast
      ring
    exact_mod_cast h
  · refine (Nat.cast_le.mpr (hX X hx)).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)

end Chvatal.Cells
