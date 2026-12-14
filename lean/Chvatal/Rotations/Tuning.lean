import Chvatal.Rotations.Rates
import Chvatal.Rotations.Menu
import Chvatal.Thinning.Neighbors

/-! # Obtaining rotation lists with uniform constants from the spanning subgraph -/

namespace Chvatal.Rotations

open Finset Thinning
open scoped Classical

structure Tuning (β γ : ℝ) (t : ℕ) where
  d : ℕ
  α : ℝ
  ρ : ℝ
  τ : ℝ
  rates : Rates t (2+1) (d+1) α ρ τ
  pos : 0 < β
  one : 1 ≤ 6 * (t : ℝ) / β
  degree : 100 * (6 * (t : ℝ) / β) ≤ d
  sparse : 6 * (t : ℝ) / β * γ ≤ threshold (6 * (t : ℝ) / β)

theorem tuning {β : ℝ} (hb : 0 < β) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, γ ≤ γ₀ → Nonempty (Tuning β γ t) := by
  obtain ⟨D,hD⟩ := exists_nat_ge (600 / β)
  obtain ⟨n,hn⟩ := rates_exist (max 1 D) (le_max_left _ _)
  obtain ⟨m,hm⟩ := exists_nat_ge β
  refine ⟨max n m,fun t ht ↦ ?_⟩
  have ha := hm.trans (Nat.cast_le.mpr (max_le_iff.mp ht).2)
  have he : 1 ≤ 6 * (t : ℝ) / β := (le_div_iff₀ hb).mpr (by linarith)
  have he' := zero_lt_one.trans_le he
  refine ⟨threshold (6 * t / β) / (6 * t / β),div_pos (threshold_pos he) he',fun γ hγ ↦ ?_⟩
  obtain ⟨α,ρ,τ,hr⟩ := hn t (max_le_iff.mp ht).1
  refine ⟨⟨_,α,ρ,τ,hr,hb,he,?_,(le_div_iff₀' he').mp hγ⟩⟩
  rw [Nat.cast_mul]
  have hh := hD.trans (Nat.cast_le.mpr (le_max_right 1 D))
  exact (show 100 * (6 * (t:ℝ) / β) = 600 / β * t by ring).trans_le
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))

variable {V : Type*} [Fintype V] [DecidableEq V]
    {β γ : ℝ} {t M f : ℕ} {G H : SimpleGraph V} {A : Set V}

theorem Tuning.lists (c : Tuning β γ t) (hGH : G ≤ H) (hf : 0 < f)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ G.neighborSet x).ncard)
    (hs : ∀ X : Finset V, X.card ≤ M →
      ((G.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    ∃ g : Copy V t → V, Lists H A 2 c.d M g := by
  obtain ⟨g,ha,hb,hc⟩ := thin_neighbors (R := fun _ : Unit ↦ A) (by simp)
    c.pos hf c.one c.sparse hd (fun v _ ↦ hl v) hs
  refine ⟨g,fun i ↦ ⟨(ha i).1,hGH (ha i).2⟩,?_,?_⟩
  · intro v
    have hh := Nat.cast_le (α := ℝ) |>.mp ((hb v).trans c.degree)
    apply le_trans _ hh
    apply card_le_card
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp he).2⟩
  · intro X hX
    exact_mod_cast hc X hX

end Chvatal.Rotations
