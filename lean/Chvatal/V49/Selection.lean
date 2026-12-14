import Chvatal.Modules.Selections

/-!
# Keeping two specified vertices in the first set

The enlargement is good for every superset. Its extra cost in each
ordinary list is at most two. Inserting the two endpoints costs at most
two more, so the first draw alone leaves enough space for both steps.
-/

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {ℓ : ℕ}

omit [Fintype V] in
lemma forced_bounds {I : Type u} [Fintype I] {S : I → Finset V} {n : I → ℕ} {p : ℝ} {P Y U : Finset V} (hp : 0 < p) (hlarge : 2 ≤ p * ℓ)
    (h : Ordinary ℓ S n) (hP : Balanced p S n P) (hU : U.card ≤ 2)
    (hsub : P ⊆ Y)
    (hgain : ∀ W ∈ lists S, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) :
    ListBounds p S n (Y ∪ U) := by
  intro i
  constructor
  · have hm := hlarge.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.long i)) hp.le)
    have hg := hgain (↑(S i) : Set V) ⟨i, rfl⟩
    rw [Set.inter_comm, ← coe_inter, Set.ncard_coe_finset, Set.inter_comm,
      ← coe_inter, Set.ncard_coe_finset] at hg
    have hh : ((S i ∩ (Y ∪ U)).card : ℝ) ≤
        ((S i ∩ P).card : ℝ) + 2 + ((S i ∩ U).card : ℝ) := by
      rw [inter_union_distrib_left]
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right hg (S i ∩ U).card)
    have hu : ((S i ∩ U).card : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card inter_subset_right).trans hU
    linarith only [hm, hh, (hP i).1, hu]
  · intro hn
    apply ((hP i).2 hn).trans
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) (hsub.trans subset_union_left)))

def FirstSelection (G : SimpleGraph V) (H : ℕ → ℕ) (b f l Q ρ : ℕ) (x y : V) : Prop :=
  ∃ (A : Levels V) (F K : SimpleGraph V) (E : Finset V),
    A.Valid G H b f l l ∧ (∀ i, 1 ≤ i → i ≤ l → A.Closed G H b f i) ∧
    A.Merged G K b f ∧ F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = f) ∧
    Tough (G.induce (↑E : Set V)) Q ∧ Expands G E ρ ∧
    BalancedFirst (firstBank A F K b f) E ∧
    Fintype.card V ≤ 2000 * E.card ∧ 200 * E.card ≤ Fintype.card V ∧ x ∈ E ∧ y ∈ E

/-- Selecting the set E for arbitrary prescribed integer toughness
and expansion. The lower bound on the ordinary lengths is absolute. -/
theorem first_selection :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ b f : ℕ, ℓ ≤ b → b ≤ f → 4 * f ≤ b^4 → Even f →
      ∀ Q ρ : ℕ, 0 < Q → ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
          Tough G t → 2 * t + 1 ≤ Nat.card V →
          ∀ (H : ℕ → ℕ) (l : ℕ) (x y : V), V49.FirstSelection G H b f l Q ρ x y := by
  obtain ⟨ℓ, hs⟩ := scale.{u,u,u} (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num)
  refine ⟨ℓ, hs.pos, ?_⟩
  intro b f hb hbf hpow he Q ρ hQ
  have hf : 0 < f := (hs.pos.trans hb).trans hbf
  obtain ⟨t₁, ht₁, hr⟩ := ready (by norm_num : (0 : ℝ) < 1 / 1000) hQ hf ℓ ρ
  let t₀ := max t₁ (2 * f * (2 * f + 1) + 2 * f)
  refine ⟨t₀, ht₁.trans_le (le_max_left _ _), ?_⟩
  intro t ht V _ _ G hg ho H l x y
  obtain ⟨A, ha, hc⟩ := Levels.exists_levels G H f l (hs.pos.trans hb)
  obtain ⟨K, hk⟩ := Levels.merge ha
  obtain ⟨F, hF, hd⟩ := hg.even_factor ho hf he ((le_max_right _ _).trans ht)
  have hh := firstBank_ok ha hk hd hbf
  have hsetup := setup_one hg ho hF hd (hh.ordinary hb hpow) hh.maxLength
    (factor_lists hd hbf A K)
  obtain ⟨P, Y, hy, hbal, hgain, hsup⟩ := prepare
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) hs
    (hr _ ((le_max_left _ _).trans ht)) hsetup
  let E := Y ∪ ({x, y} : Finset V)
  have he' := hsup E subset_union_left ()
  rw [part_single] at he'
  have hu : ({x, y} : Finset V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have h := first_estimate (forced_bounds (by norm_num) hs.margin hsetup.ordinary
    hbal hu hy hgain)
  obtain ⟨h₁, h₂⟩ := factor_size hf hd (factor_rows hd hbf) h
  exact ⟨A, F, K, E, ha, hc, hk, hF, hd, he'.1, he'.2, h,
    h₁, h₂, by simp [E], by simp [E]⟩

end

end Chvatal.V49
