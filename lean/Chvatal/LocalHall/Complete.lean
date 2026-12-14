import Chvatal.LocalHall.SpacedCover

/-!
# Thresholds for the spaced cover

The lower cutoff on the test scale u depends on t alone, and the
lower cutoff on the degree f depends only on the density parameter.
The exponent controlling the sparse sets enters through the short
cover lemma, here supplied for any cutoff M at least u.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Cells Rotations Filter

universe v

def SpacedCover (β γ : ℝ) (t f u M : ℕ) : Prop :=
  ∀ {V : Type v} [Fintype V] {J F P : SimpleGraph V} {d : V → ℕ} {A B C : Set V},
    Disjoint A B → Disjoint A C → Disjoint B C → F ≤ J →
    Expands J A t → (∀ x, (F.neighborSet x).ncard ≤ f) →
    (∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard) →
    (∀ x, β * (f : ℝ) ≤ (B ∩ F.neighborSet x).ncard) →
    (∀ x, β * (f : ℝ) ≤ (C ∩ F.neighborSet x).ncard) →
    (∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) →
    Prescription P d A B C →
    ∀ (rel : C → C → Prop), (∀ v, rel v v) → (∀ v w, rel v w → rel w v) →
    (∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.001 : ℝ)) →
      ∃ H, Spaced (J ⊔ P) P d C rel H

theorem spaced_cover {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) :
    ∀ᶠ t : ℕ in atTop, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ f₀ u₀ : ℕ, ∀ {γ : ℝ} {f u M : ℕ},
      γ ≤ γ₀ → f₀ ≤ f → u₀ ≤ u → u ≤ M → ShortQuota.{v} β γ t f u M →
      SpacedCover.{v} β γ t f u M := by
  obtain ⟨f₀,hf₀⟩ := eventually_atTop.1 (triples.{v} hb hb')
  filter_upwards [Triples.network.{v} hb, pivot_scale, eventually_ge_atTop 32,
    eventually_power (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) < 0.01 by norm_num)]
    with t hn ht ht₁ ht₂
  obtain ⟨γ₀,hγ₀,hn⟩ := hn
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.1 (Cuts.eventually_cast ((t : ℝ) ^ (1000 : ℝ)))
  refine ⟨γ₀,hγ₀,max f₀ 1,max u₀ 2,?_⟩
  intro γ f u M hγ hf hu hM q V _ J F P d A B C hab hac hbc hle he hd ha hb hc hs hp
    rel hr hsym hrel
  have hell := ell_large (show 1 < t by omega) (show 1 ≤ u by omega) (hu₀ _ (by omega))
  obtain ⟨T⟩ := hf₀ f (by omega) F B C hbc hd hb hc
  obtain ⟨W⟩ := hn γ hγ T (by omega) hd hs
  exact W.spaced q ht ht₁ ht₂ (by omega) hell hM hab hac hle he hd ha hs hp rel hr hsym hrel

end Chvatal.LocalHall
