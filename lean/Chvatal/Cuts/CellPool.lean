import Chvatal.Cuts.CellCollect
import Chvatal.Cuts.CellBudget

/-! # The common family of matching tests on marks -/

namespace Chvatal.Cuts

open Finset Join.Sample Groups
open scoped Classical

variable {V X : Type*} [DecidableEq V] {cell : V → X} {G : SimpleGraph V}
    {T : SimpleGraph X} {b B P n J j a : ℕ} {D θ t h ζ : ℝ}
    {F : Family X} {R : Lists X} {L : ℕ → Set X → Tests V}

structure Limits (b B P : ℕ) (D ζ : ℝ) : Prop where
  bpos : 0 < b
  Bpos : 0 < B
  Ppos : 0 < P
  pos : 0 < ζ
  minimum : 1 ≤ D*b
  aux : spread P B b ≤ b^2
  labels : 4*P*Real.log (24*B*b) ≤ ζ*b
  groups : Real.log (cellFactor b) + 80 ≤ ζ * (D*b)

lemma CellPlan.charge (p : CellPlan G T cell b B P (2^n) J t θ F R L)
    (w : Limits b B P D ζ) (v : V) (j a : ℕ) :
    (#{M ∈ selectedTests F L D b (2^n) a | v ∈ support M ∧ M.card = j}:ℝ) ≤
      Real.exp (2*ζ * j) / 2^(n+1) / 2^(a+1) := by
  by_cases hh : {M ∈ selectedTests F L D b (2^n) a | v ∈ support M ∧ M.card = j}.Nonempty
  · obtain ⟨M,hm⟩ := hh
    obtain ⟨hm',_,he⟩ := mem_filter.mp hm
    obtain ⟨ha,_,_,hj⟩ := p.valid hm'
    rw [he] at hj
    have hj₀ : 0 < j := by
      have hh' := w.minimum.trans ((cutoff_lower (by positivity : 0 < 2^n) ha w.minimum).trans hj)
      exact_mod_cast hh'
    have hb := cell_budget w.bpos ha w.pos w.groups hj
    have hd : (spread P B b:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast w.aux
    apply (p.count (D := D) w.bpos w.Bpos w.Ppos ha hj₀ w.pos w.labels v).trans
    rw [← mul_assoc _ (↑(1+b^a*a:ℕ) : ℝ) (Real.exp (ζ * j))]
    have hc := cap_nonneg (by unfold cellBase; positivity : 0 ≤ cellBase b (2^n)) a
    calc
      _ ≤ ((b:ℝ)^2 * cap (cellBase b (2^n)) a * (↑(1+b^a*a:ℕ) : ℝ)) * Real.exp (ζ*j) := by
        gcongr
      _ ≤ (Real.exp (ζ * j) / 2^(n+1) / 2^(a+1)) * Real.exp (ζ*j) := by
        exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by
        rw [show 2*ζ*j = ζ*j + ζ*j by ring,Real.exp_add]
        ring
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    positivity

variable [Finite V] [Finite X]

theorem cell_pool {k : ℕ} (ht : T.Connected) (s : Sizes cell b B)
    (hs : ∀ n : ℕ, CellSupply G cell (2^n) P (rate h (7/8) (2^n)))
    (hh : 0 < h) (w : Limits b B P D ζ) (hk : k ≤ D*b)
    (hj : 0 < J) (hb : (10:ℝ)^10 ≤ (b:ℝ)^6)
    (hK : (10:ℝ)^10*2*(spread P B b:ℝ)^2*J ≤ (b:ℝ)^6)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hl : 2/θ * 12 ≤ b) :
    ∃ W : Tests V, Bundle k (2*ζ) W ∧ (∀ M ∈ W, ∀ e ∈ M, G.Adj e.1 e.2) ∧
      ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
        (∀ M ∈ W, θ * M.card ≤ ((retain M A).card:ℝ)) →
        ∀ n : ℕ, Protected T H (2^n) (J*2^n)
          (16*P*D/h * ((2:ℝ)^n)^(15/16:ℝ)) (8*B/h * ((2:ℝ)^n)^(15/16:ℝ)) := by
  choose F R L p using fun n ↦ cell_plan ht s (hs n) (by positivity) hj hb hK hθ hr hl
  let C (n : ℕ) := selectedTests (F n) (L n) D b (2^n)
  let _ : Finite (Finset (V × V)) :=
    Finite.of_injective (fun m ↦ (m : Set (V × V))) Finset.coe_injective
  let W := pool (fun n ↦ pool (C n))
  have hv (M : Finset (V × V)) (hm : M ∈ W) :
      Matching M ∧ (∀ e ∈ M, G.Adj e.1 e.2) ∧ k ≤ M.card := by
    obtain ⟨n,hn⟩ := mem_pool.mp hm
    obtain ⟨a,ha⟩ := mem_pool.mp hn
    obtain ⟨ha',hm',he,hj'⟩ := (p n).valid ha
    have hu := cutoff_lower (by positivity : 0 < 2^n) ha' w.minimum
    exact ⟨hm',he,Nat.cast_le.mp (hk.trans (hu.trans hj'))⟩
  refine ⟨W,⟨fun M hm ↦ (hv M hm).1,fun M hm ↦ (hv M hm).2.2,?_⟩,
    fun M hm ↦ (hv M hm).2.1,?_⟩
  · intro x j
    refine pool_bound (by positivity) (fun n ↦ pool (C n)) (fun M ↦ x ∈ support M ∧ M.card = j) ?_
    intro n
    exact pool_bound (by positivity) (C n) (fun M ↦ x ∈ support M ∧ M.card = j)
      ((p n).charge w x j)
  · intro A H hle hpr htest n
    have hv (a : ℕ) (M : Finset (V × V)) (hm : M ∈ C n a) :=
      htest M (mem_pool.mpr ⟨n,mem_pool.mpr ⟨a,hm⟩⟩)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (p n).protected s hh w.Ppos w.minimum (by positivity) hle hpr hv

end Chvatal.Cuts
