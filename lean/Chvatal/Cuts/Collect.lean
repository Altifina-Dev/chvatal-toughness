import Chvatal.Cuts.Budget
import Chvatal.Cuts.Pool

/-! # The tests retained for a given scale and boundary size -/

namespace Chvatal.Cuts

open SimpleGraph Finset Join.Sample Groups
open scoped Classical

variable {V : Type*} [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    {r a j L : ℕ} {t θ D : ℝ} {F : Family V} {R : Lists V}
    {B : ℕ → Set V → Tests V}

noncomputable def collect (F : Family V) (B : ℕ → Set V → Tests V)
    (D : ℝ) (r a : ℕ) : Tests V :=
  ((F a).biUnion (B a)).filter (fun M ↦ threshold D r a ≤ (M.card:ℝ))

omit [Finite V] in
lemma mem_collect {M : Finset (V × V)} : M ∈ collect F B D r a ↔
    (∃ U ∈ F a, M ∈ B a U) ∧ threshold D r a ≤ M.card := by
  simp only [collect,mem_filter,mem_biUnion]

omit [Finite V] in
lemma Plan.valid (h : Plan G T r L t θ F R B) {M : Finset (V × V)}
    (hm : M ∈ collect F B D r a) : 0 < a ∧ Matching M ∧ (∀ e ∈ M, G.Adj e.1 e.2) ∧
      threshold D r a ≤ M.card := by
  obtain ⟨⟨U,hu,hb⟩,hj⟩ := mem_collect.mp hm
  obtain ⟨_,hc,he⟩ := ((h.generated _ _).mp hu).1
  exact ⟨he ▸ hc,((h.tests _ _ hu).good _ hb).matching,((h.tests _ _ hu).good _ hb).adj,hj⟩

omit [Finite V] in
lemma Plan.count (h : Plan G T r L t θ F R B) (v : V) (ha : 0 < a) :
    (#{M ∈ collect F B D r a | v ∈ Join.Sample.support M ∧ M.card = j} : ℝ) ≤
      2 * cap (base r) a * (↑(1+L^a*a:ℕ) : ℝ) := by
  let S := {U ∈ F a | v ∈ R a U}
  have hs : {M ∈ collect F B D r a | v ∈ Join.Sample.support M ∧ M.card = j} ⊆ S.biUnion (B a) := by
    intro M hm
    obtain ⟨hm,hv,_⟩ := mem_filter.mp hm
    obtain ⟨⟨U,hu,hb⟩,_⟩ := mem_collect.mp hm
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,((h.tests a U hu).good M hb).inside hv⟩,hb⟩
  have hb (U : Set V) (hu : U ∈ S) : ((B a U).card : ℝ) ≤ (↑(1+L^a*a:ℕ) : ℝ) :=
    Nat.cast_le.mpr (h.tests a U (mem_filter.mp hu).1).number
  calc
    _ ≤ ∑ U ∈ S, ((B a U).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _U ∈ S, (↑(1+L^a*a:ℕ) : ℝ) := sum_le_sum hb
    _ = (S.card:ℝ) * (↑(1+L^a*a:ℕ) : ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.freq _ ha v) (by positivity)

omit [Finite V] in
lemma Plan.charge {n : ℕ} {ζ : ℝ} (h : Plan G T (2^n) L t θ F R B)
    (hl : 1 ≤ L) (hz : 0 < ζ) (hd : Real.log (factor L) + 40 ≤ ζ * D)
    (v : V) (j a : ℕ) :
    (#{M ∈ collect F B D (2^n) a | v ∈ Join.Sample.support M ∧ M.card = j}:ℝ) ≤
      Real.exp (ζ * j) / 2^(n+1) / 2^(a+1) := by
  by_cases hh : {M ∈ collect F B D (2^n) a | v ∈ Join.Sample.support M ∧ M.card = j}.Nonempty
  · obtain ⟨M,hm⟩ := hh
    obtain ⟨hm',_,he⟩ := mem_filter.mp hm
    obtain ⟨ha,_,_,hj⟩ := h.valid hm'
    rw [he] at hj
    exact (h.count (D := D) (j := j) v ha).trans (budget hl ha hz hd hj)
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    positivity

lemma threshold_lower (hr : 0 < r) (ha : 0 < a) (hd : 0 ≤ D) :
    D ≤ threshold D r a := by
  have he : 1 ≤ (r:ℝ)^(1/8:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
  exact (le_mul_of_one_le_right hd (by exact_mod_cast ha : (1:ℝ) ≤ a)).trans
    (le_mul_of_one_le_right (by positivity) he)

end Chvatal.Cuts
