import Chvatal.Cuts.CellControl

/-! # Collecting the tests for cells and applying them to a deletion -/

namespace Chvatal.Cuts

open Finset Join.Sample Groups
open scoped Classical

variable {V X : Type*} [DecidableEq V] {cell : V → X} {G : SimpleGraph V}
    {T H : SimpleGraph X} {A : Finset V} {b B P r J j a : ℕ} {D θ t h ζ : ℝ}
    {F : Family X} {R : Lists X} {L : ℕ → Set X → Tests V}

noncomputable def selectedTests (F : Family X) (L : ℕ → Set X → Tests V)
    (D : ℝ) (b r a : ℕ) : Tests V :=
  ((F a).biUnion (L a)).filter (fun M ↦ cutoff D b r a ≤ (M.card:ℝ))

lemma mem_selectedTests {M : Finset (V × V)} : M ∈ selectedTests F L D b r a ↔
    (∃ U ∈ F a, M ∈ L a U) ∧ cutoff D b r a ≤ M.card := by
  simp only [selectedTests,mem_filter,mem_biUnion]

lemma CellPlan.valid (p : CellPlan G T cell b B P r J t θ F R L) {M : Finset (V × V)}
    (hm : M ∈ selectedTests F L D b r a) : 0 < a ∧ Matching M ∧ (∀ e ∈ M, G.Adj e.1 e.2) ∧
      cutoff D b r a ≤ M.card := by
  obtain ⟨⟨U,hu,hb⟩,hj⟩ := mem_selectedTests.mp hm
  obtain ⟨_,hc,he⟩ := ((p.generated _ _).mp hu).1
  exact ⟨he ▸ hc,((p.tests _ _ hu).good _ hb).matching,((p.tests _ _ hu).good _ hb).adj,hj⟩

lemma CellPlan.count (p : CellPlan G T cell b B P r J t θ F R L)
    (hb : 0 < b) (hB : 0 < B) (hp : 0 < P) (ha : 0 < a)
    (hj : 0 < j) (hz : 0 < ζ) (hc : 4*P*Real.log (24*B*b) ≤ ζ*b) (v : V) :
    (#{M ∈ selectedTests F L D b r a | v ∈ support M ∧ M.card = j} : ℝ) ≤
      spread P B b * cap (cellBase b r) a * ((↑(1+b^a*a:ℕ) : ℝ) * Real.exp (ζ * j)) := by
  let S := {U ∈ F a | cell v ∈ R a U}
  let E (U : Set X) := {M ∈ L a U | M.card = j}
  have hs : {M ∈ selectedTests F L D b r a | v ∈ support M ∧ M.card = j} ⊆ S.biUnion E := by
    intro M hm
    obtain ⟨hm,hv,hj'⟩ := mem_filter.mp hm
    obtain ⟨⟨U,hu,hl⟩,_⟩ := mem_selectedTests.mp hm
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,((p.tests a U hu).good M hl).inside hv⟩,
      mem_filter.mpr ⟨hl,hj'⟩⟩
  let C := (↑(1+b^a*a:ℕ) : ℝ) * Real.exp (ζ * j)
  have he (U : Set X) (hu : U ∈ S) : ((E U).card:ℝ) ≤ C := by
    have hg := p.tests a U (mem_filter.mp hu).1
    by_cases hn : (E U).Nonempty
    · obtain ⟨M,hm⟩ := hn
      obtain ⟨hl,hj'⟩ := mem_filter.mp hm
      have heq := (hg.good M hl).size.symm.trans hj'
      have hbin := binomial hb hB hp (by rw [heq]; exact hj : 0 < slots P (demand t (cell ⁻¹' U))) hc
      rw [heq] at hbin
      have hm' := (card_le_card (filter_subset (fun N ↦ N.card = j) (L a U))).trans hg.number
      apply (Nat.cast_le.mpr (show (E U).card ≤ _ from hm')).trans
      unfold C
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add hbin (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by positivity)))
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      unfold C
      positivity
  calc
    _ ≤ ∑ U ∈ S, ((E U).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _U ∈ S, C := sum_le_sum he
    _ = (S.card:ℝ) * C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (p.freq _ ha _) (by unfold C; positivity)

theorem CellPlan.protected [Finite V] [Finite X]
    (p : CellPlan G T cell b B P r J (rate h (7/8) r) θ F R L)
    (s : Sizes cell b B) (hh : 0 < h) (hp : 0 < P) (hd : 1 ≤ D*b) (hr : 0 < r)
    (hle : T ≤ H) (hpr : Represents G H cell A)
    (hs : ∀ a, ∀ M ∈ selectedTests F L D b r a, θ * M.card ≤ ((retain M A).card:ℝ)) :
    Protected T H r (J*r) (16*P*D/h * (r:ℝ)^(15/16:ℝ)) (8*B/h * (r:ℝ)^(15/16:ℝ)) := by
  refine ⟨F,R,p.generated,p.contain,?_⟩
  intro Z Y hy U hu hf
  have ha := ((p.generated _ _).mp hf).1.2.1
  by_cases hj : (slots P (edgeGoal cell h r U):ℝ) < cutoff D b r (cost T U)
  · exact Or.inl (short_cell s hh hp hd hr ha hj)
  have hk : 1 ≤ (slots P (edgeGoal cell h r U):ℝ) :=
    hd.trans ((cutoff_lower hr ha hd).trans (le_of_not_gt hj))
  have hk' : 0 < slots P (edgeGoal cell h r U) := by exact_mod_cast hk
  apply Or.inr
  apply long_cell s hh hr (hk'.trans_le (Nat.div_le_self _ _))
  have ht := p.tests _ _ hf
  refine ht.effect hk' A H hle hpr (fun M hm ↦ hs _ M (mem_selectedTests.mpr
    ⟨⟨U,hf,hm⟩,?_⟩)) Z Y hy hu
  rw [(ht.good _ hm).size]
  exact le_of_not_gt hj

end Chvatal.Cuts
