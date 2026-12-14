import Chvatal.Cuts.Avoid
import Chvatal.Cuts.Represent

/-! # Forcing the surviving edges to reach distinct labels -/

namespace Chvatal.Cuts.External

open Finset Join.Sample Outside
open scoped Classical

variable {V X I : Type*} [Finite V] [Finite X] [DecidableEq V]
    {cell : V → X} {G : SimpleGraph V} {U : I → Set X} {l : I → ℕ}
    {P K B b : ℕ} (S : Selection G (fun i ↦ cell ⁻¹' U i) l P K) (i : I)

omit [DecidableEq V] in
lemma labels_bounds (s : Sizes cell b B) :
    (labels S i).ncard ≤ l i ∧ l i ≤ B*b*(labels S i).ncard := by
  let y (j : Fin (l i)) := S.outside ⟨i,j⟩
  have hh : Set.range y ⊆ cell ⁻¹' labels S i := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j,rfl⟩
  have he := (Set.ncard_le_ncard hh).trans (s.bounds _).2
  rw [Set.ncard_range_of_injective (show Function.Injective y from S.distinct i),Nat.card_fin] at he
  refine ⟨?_,he⟩
  unfold labels
  rw [← Set.image_univ]
  exact (Set.ncard_image_le).trans_eq (by rw [Set.ncard_univ,Nat.card_fin])

theorem one_avoid (s : Sizes cell b B) (hp : 0 < P) (hm : 0 < l i)
    (W : Set X) (hw : W.ncard ≤ avoidSize B b (l i)) :
    ∃ N, LeafTest G (cell ⁻¹' (U i ∪ labels S i)) (slots P (l i)) N ∧
      ∀ e ∈ N, cell e.1 ∈ U i ∧ cell e.2 ∈ labels S i ∧ cell e.2 ∉ U i ∧ cell e.2 ∉ W := by
  obtain ⟨M,he⟩ := avoid S i s hp hm W hw
  refine ⟨M.matching id,⟨M.matching_good Function.injective_id,?_,
    M.matching_card Function.injective_id,?_⟩,?_⟩
  · intro e hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    exact M.adj j
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨e,hn,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hn
      exact Or.inl (he j).1
    · obtain ⟨e,hn,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hn
      exact Or.inr (he j).2.1
  · intro e hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    exact he j

theorem tests (s : Sizes cell b B) (hp : 0 < P) {θ : ℝ} (hθ : 0 < θ)
    (hj : 0 < slots P (l i)) :
    ∃ D : Tests V, D.card ≤ (l i).choose (avoidSize B b (l i)) ∧
      (∀ N ∈ D, LeafTest G (cell ⁻¹' (U i ∪ labels S i)) (slots P (l i)) N) ∧
      ∀ (A : Finset V) (H : SimpleGraph X), Represents G H cell A →
        (∀ N ∈ D, θ * N.card ≤ ((retain N A).card:ℝ)) →
        ∀ (r : ℕ) Z Y, Slice H r Z Y → U i ⊆ Y →
          l i ≤ 4*B*b*(((U i ∪ labels S i) \ U i) ∩ (Z ∪ Y)).ncard := by
  have hb := s.pos
  have hB := s.one
  have hm : 0 < l i := hj.trans_le (Nat.div_le_self _ _)
  let k := avoidSize B b (l i)
  let R := (labels S i).toFinite.toFinset
  have hc : R.card = (labels S i).ncard := (Set.ncard_eq_toFinset_card _).symm
  obtain ⟨hr,hr'⟩ := labels_bounds S i s
  have hk : k ≤ R.card := by
    rw [hc]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*B*b)
    apply (Nat.mul_div_le _ _).trans
    apply hr'.trans
    gcongr
    omega
  let F := R.powersetCard k
  have ht (w : F) : (↑w.val : Set X).ncard ≤ k := by
    rw [Set.ncard_coe_finset,(mem_powersetCard.mp w.property).2]
  choose test hg he using fun w : F ↦ one_avoid S i s hp hm _ (ht w)
  refine ⟨univ.image test,?_,?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_coe]
    unfold F
    rw [card_powersetCard,hc]
    exact Nat.choose_le_choose _ hr
  · intro N hn
    obtain ⟨w,_,rfl⟩ := mem_image.mp hn
    exact hg w
  intro A H hrep hret r Z Y hs hu
  let E := ((U i ∪ labels S i) \ U i) ∩ (Z ∪ Y)
  by_contra! h
  have hE : E.ncard ≤ k := by
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 4*B*b)).mpr
      (by rw [Nat.mul_comm]; exact h.le)
  have he' : E.toFinite.toFinset ⊆ R := by
    intro x hx
    have hh : x ∈ E := (Set.Finite.mem_toFinset _).mp hx
    exact (Set.Finite.mem_toFinset _).mpr (hh.1.1.resolve_left hh.1.2)
  obtain ⟨W,hw,hw',hwk⟩ := exists_subsuperset_card_eq he'
    (by rwa [← Set.ncard_eq_toFinset_card]) hk
  let w : F := ⟨W,mem_powersetCard.mpr ⟨hw',hwk⟩⟩
  have hl := hret _ (mem_image_of_mem test (mem_univ w))
  rw [(hg w).size] at hl
  have hn := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < θ * slots P (l i)) hl)
  obtain ⟨e,hne⟩ := card_pos.mp hn
  obtain ⟨hne,hx,hy⟩ := mem_filter.mp hne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he w e hne
  apply h₄
  apply hw
  apply (Set.Finite.mem_toFinset _).mpr
  refine ⟨⟨Or.inr h₂,h₃⟩,?_⟩
  by_cases hY : cell e.2 ∈ Y
  · exact Or.inr hY
  have hadj := (hrep _ hx _ hy ((hg w).adj e hne)).resolve_left (fun eq ↦ h₃ (eq ▸ h₁))
  exact Or.inl (hs.closed _ (hu h₁) _ hY hadj)

end Chvatal.Cuts.External
