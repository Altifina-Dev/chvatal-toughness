import Chvatal.Modules.Bank
import Chvatal.Factor
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The first set E

Apply the sparse selection lemma to the four collections of lists
from the levels construction. The two-sided estimate for all factor
neighborhoods gives a bound for the size of the selected set itself.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G K F : SimpleGraph V}
    {b f l ℓ t Q ρ : ℕ} {H : ℕ → ℕ} {A : Levels V} {B : Set (Finset V)} {Y : Finset V}

omit [DecidableEq V] in
lemma factor_sum (h : ∀ x, (F.neighborSet x).ncard = f) (Y : Finset V) :
    ∑ x, (offers F Y x).card = Y.card * f := by
  have hh (y : V) : (univ.bipartiteBelow F.Adj y).card = f := by
    have he : univ.bipartiteBelow F.Adj y = offers F univ y := by
      ext x
      exact mem_filter.trans ((and_congr_right (fun _ ↦ F.adj_comm x y)).trans mem_filter.symm)
    rw [he, Join.offers_card, coe_univ, Set.inter_univ, h]
  calc
    _ = ∑ y ∈ Y, (univ.bipartiteBelow F.Adj y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow F.Adj
    _ = _ := sum_const_nat (fun y _ ↦ hh y)

def BalancedFirst (B : Set (Finset V)) (Y : Finset V) : Prop :=
  ∀ W ∈ B, W.card ≤ 2000 * (W ∩ Y).card ∧ 200 * (W ∩ Y).card ≤ W.card

omit [Fintype V] in
lemma first_estimate {B : Set (Finset V)} (h : ListBounds (1 / 1000) (row B) (sizes B) Y) :
    BalancedFirst B Y := by
  intro W hw
  obtain ⟨hu, hl⟩ := h ⟨W, hw⟩
  change ((W ∩ Y).card : ℝ) ≤ 5 * (1/1000) * W.card at hu
  change (W.card : ℝ) ≤ 2000 * W.card → (1/1000) * W.card / 2 ≤ ((W ∩ Y).card : ℝ) at hl
  have hl' := hl (by linarith [Nat.cast_nonneg (α := ℝ) W.card])
  constructor
  · have hh : (W.card : ℝ) ≤ 2000 * (W ∩ Y).card := by linarith
    exact_mod_cast hh
  · have hh : 200 * ((W ∩ Y).card : ℝ) ≤ W.card := by linarith
    exact_mod_cast hh

lemma factor_size (hf : 0 < f) (hd : ∀ x, (F.neighborSet x).ncard = f)
    (hb : ∀ x, offers F univ x ∈ B) (hy : BalancedFirst B Y) :
    Fintype.card V ≤ 2000 * Y.card ∧ 200 * Y.card ≤ Fintype.card V := by
  have hh (x : V) : f ≤ 2000 * (offers F Y x).card ∧ 200 * (offers F Y x).card ≤ f := by
    have he : (offers F univ x) ∩ Y = offers F Y x := by
      ext v
      simp [offers, and_comm]
    have h := hy _ (hb x)
    rwa [he, Join.offers_card F univ, coe_univ, Set.inter_univ, hd] at h
  have ha := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (hh v).1)
  have hc := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (hh v).2)
  rw [← mul_sum, factor_sum hd, sum_const, card_univ, smul_eq_mul, ← Nat.mul_assoc] at ha hc
  exact ⟨le_of_mul_le_mul_right ha hf, le_of_mul_le_mul_right hc hf⟩

def FirstSelection (G : SimpleGraph V) (H : ℕ → ℕ) (b f l Q ρ : ℕ) : Prop :=
  ∃ (A : Levels V) (F K : SimpleGraph V) (E : Finset V),
    A.Valid G H b f l l ∧ (∀ i, 1 ≤ i → i ≤ l → A.Closed G H b f i) ∧
    A.Merged G K b f ∧ F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = f) ∧
    Tough (G.induce (↑E : Set V)) Q ∧ Expands G E ρ ∧
    BalancedFirst (firstBank A F K b f) E ∧
    Fintype.card V ≤ 2000 * E.card ∧ 200 * E.card ≤ Fintype.card V

/-- Selecting the set E for arbitrary prescribed integer toughness
and expansion. The lower bound on the ordinary lengths is absolute. -/
theorem first_selection :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ b f : ℕ, ℓ ≤ b → b ≤ f → 4 * f ≤ b^4 → Even f →
      ∀ Q ρ : ℕ, 0 < Q → ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
          Tough G t → 2 * t + 1 ≤ Nat.card V →
          ∀ (H : ℕ → ℕ) (l : ℕ), FirstSelection G H b f l Q ρ := by
  obtain ⟨ℓ, hs⟩ := scale.{u,u,u} (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num)
  refine ⟨ℓ, hs.pos, ?_⟩
  intro b f hb hbf hpow he Q ρ hQ
  have hf : 0 < f := (hs.pos.trans hb).trans hbf
  obtain ⟨t₁, ht₁, hr⟩ := ready (by norm_num : (0 : ℝ) < 1 / 1000) hQ hf ℓ ρ
  let t₀ := max t₁ (2 * f * (2 * f + 1) + 2 * f)
  refine ⟨t₀, ht₁.trans_le (le_max_left _ _), ?_⟩
  intro t ht V _ _ G hg ho H l
  obtain ⟨A, ha, hc⟩ := Levels.exists_levels G H f l (hs.pos.trans hb)
  obtain ⟨K, hk⟩ := Levels.merge ha
  obtain ⟨F, hF, hd⟩ := hg.even_factor ho hf he ((le_max_right _ _).trans ht)
  have hh := firstBank_ok ha hk hd hbf
  obtain ⟨E, hq, hex, hB⟩ := select_one (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num)
    hs (hr _ ((le_max_left _ _).trans ht)) hg ho hF hd
    (hh.ordinary hb hpow) hh.maxLength (factor_lists hd hbf A K)
  have h := first_estimate hB
  exact ⟨A, F, K, E, ha, hc, hk, hF, hd, hq, hex, h,
    factor_size hf hd (factor_rows hd hbf) h⟩

end

end Chvatal.Modules
