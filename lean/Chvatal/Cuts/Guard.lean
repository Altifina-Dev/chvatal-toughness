import Chvatal.Cuts.AvoidTest
import Chvatal.Cuts.Binomial

/-! # The two kinds of tests for a group of cells -/

namespace Chvatal.Cuts

open Finset Join.Sample
open scoped Classical

variable {V X I : Type*} [Finite V] [Finite X] [DecidableEq V]
    {cell : V → X} {G : SimpleGraph V} {T : SimpleGraph X} {U : I → Set X} {l : I → ℕ}
    {P K B b a k r : ℕ} {θ t : ℝ}

structure Guard (G : SimpleGraph V) (T : SimpleGraph X) (cell : V → X)
    (b B P r l n : ℕ) (θ : ℝ) (U R : Set X) (D : Tests V) : Prop where
  number : D.card ≤ l.choose (avoidSize B b l) + n
  good : ∀ M ∈ D, LeafTest G (cell ⁻¹' R) (slots P l) M
  effect : 0 < slots P l → ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
    (∀ M ∈ D, θ * M.card ≤ ((retain M A).card : ℝ)) →
      ∀ Z Y, Slice H r Z Y → U ⊆ Y → l ≤ 4*B*b*(((R \ U) ∩ (Z ∪ Y)).ncard)

omit [Finite V] [Finite X] in
lemma no_guard {m n : ℕ} {U R : Set X} (hj : ¬ 0 < slots P m) :
    Guard G T cell b B P r m n θ U R ∅ :=
  ⟨by simp,by simp,fun h ↦ (hj h).elim⟩

lemma guard_weak (s : Sizes cell b B) (hp : 0 < P) (hθ : 0 < θ)
    (S : Outside.Selection G (fun i ↦ cell ⁻¹' U i) l P K) (i : I) (r n : ℕ) :
    ∃ D, Guard G T cell b B P r (l i) n θ (U i) (U i ∪ External.labels S i) D := by
  by_cases hj : 0 < slots P (l i)
  · obtain ⟨D,hd,hg,he⟩ := External.tests S i s hp hθ hj
    exact ⟨D,hd.trans (Nat.le_add_right _ _),hg,fun _ A H _ hpr hr ↦ he A H hpr hr r⟩
  · exact ⟨∅,no_guard hj⟩

lemma guard_strong {m : ℕ} {A : Set X} (ht : T.Connected)
    (hu : Eligible T r a A) (hn : ¬ Weak G cell r (slots P m) A)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k) :
    ∃ D, Guard G T cell b B P r m (k*a) θ A A D := by
  by_cases hj : 0 < slots P m
  · have ha : 0 < a := hu.2.2 ▸ hu.2.1
    obtain ⟨D,hd,hg,he⟩ := cell_internal ht (hu.1.proper ht) hu.2.2 ha hn hj hθ hr hk
    exact ⟨D,hd.trans (Nat.le_add_left _ _),hg,
      fun _ A H hle hpr hh Z Y hs hy ↦ (he A H hle hpr hh Z Y hs hy).elim⟩
  · exact ⟨∅,no_guard hj⟩

def spread (P B b : ℕ) := 1 + P*(B*b)

omit [Finite V] [Finite X] [DecidableEq V] in
lemma CellSupply.demand_le (h : CellSupply G cell r P t) (Y : Set V) :
    demand t Y ≤ P*Y.ncard := by
  have he : (demand t Y:ℝ) ≤ (P:ℝ)*Y.ncard := by
    have := h.size
    have := h.pos
    exact (Nat.floor_le (by positivity : 0 ≤ t*Y.ncard)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact_mod_cast he

omit [DecidableEq V] [Finite X] in
lemma External.total [Finite I] (s : Sizes cell b B)
    (S : Outside.Selection G (fun i ↦ cell ⁻¹' U i) l P K) (x : X) :
    {a | cell (S.outside a) = x}.ncard ≤ K*(B*b) := by
  let W := {v | cell v = x}
  change (S.outside ⁻¹' W).ncard ≤ _
  rw [fibre_sum]
  have hb := sum_le_card_nsmul W.toFinite.toFinset (fun v ↦ {j | S.outside j = v}.ncard)
    K (fun v _ ↦ S.total v)
  rw [smul_eq_mul,← Set.ncard_eq_toFinset_card,mul_comm W.ncard] at hb
  exact hb.trans (Nat.mul_le_mul_left _ (s.upper x))

end Chvatal.Cuts
