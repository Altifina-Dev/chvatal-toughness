import Chvatal.Groups.Envelopes

/-! # The bound on the number of groups through each vertex, Lemma 3.1 -/

namespace Chvatal.Groups

open Finset
open scoped Classical

variable {V : Type*} {F : Family V} {R : Lists V} {K A B : ℝ} {a b m J r : ℕ}

/-- A representation using one center and a set of satellites of the
same parameter. Further restrictions on the merge only improve the bound. -/
def Star (F : Family V) (R : Lists V) (a b m : ℕ) (D : Set V) : Prop :=
  ∃ U ∈ F a, ∃ M : Finset (Set V), M.card = m ∧
    (∀ W ∈ M, W ∈ F b ∧ (R a U ∩ R b W).Nonempty) ∧ D = glue U M

def Merged (F : Family V) (R : Lists V) (J r b : ℕ) (D : Set V) : Prop :=
  ∃ a m, Rule J a b m ∧ r = a + m*b ∧ Star F R a b m D

variable [Finite V]

lemma Star.mem_cases {D : Set V} {v : V} (h : Star F R a b m D) (hv : v ∈ D) :
    D ∈ centerCase F R a b m v ∪ leafCase F R a b m v := by
  obtain ⟨U,hu,M,hm,hw,rfl⟩ := h
  have hs : M ⊆ touching F R b (R a U) := fun W hW ↦ hit (hw W hW).1 (hw W hW).2
  rcases hv with hv|hv
  · exact mem_union.mpr (.inl (mem_biUnion.mpr
      ⟨U,mem_filter.mpr ⟨hu,hv⟩,mem_image.mpr ⟨M,mem_powersetCard.mpr ⟨hs,hm⟩,rfl⟩⟩))
  obtain ⟨W,hv⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hW,hv⟩ := Set.mem_iUnion.mp hv
  have hh : U ∈ touching F R a (R b W) := hit hu (by rw [Set.inter_comm]; exact (hw W hW).2)
  refine mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨W,mem_filter.mpr ⟨(hw W hW).1,hv⟩,mem_biUnion.mpr ⟨U,hh,mem_image.mpr
      ⟨M.erase W,mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,?_⟩,?_⟩⟩⟩))
  · rw [card_erase_of_mem hW, hm]
  · rw [insert_erase hW]

structure Setup (F : Family V) (R : Lists V) (K A B : ℝ) (J : ℕ) : Prop where
  pos : 0 < K
  size : 10^10 * (A * B * J) ≤ K
  hA : 0 ≤ A
  hB : 0 ≤ B
  hJ : 1 ≤ J
  length : ∀ r, 0 < r → ∀ U ∈ F r, ((R r U).ncard : ℝ) ≤ A * r
  uses : ∀ r, 0 < r → (∀ v, ((through F r v).card : ℝ) ≤ cap K r) →
    ∀ v, (#{U ∈ F r | v ∈ R r U} : ℝ) ≤ B * cap K r
  initial : ∀ r, 0 < r → ∀ v,
    (#{D ∈ through F r v | ¬ ∃ b, Merged F R J r b D} : ℝ) ≤ cap K r / 2

lemma one_parameter (h : Setup F R K A B J) (v : V)
    (ih : ∀ s < r, 0 < s → Good F R K A B s) :
    (#{D ∈ through F r v | Merged F R J r b D} : ℝ) ≤
      cap K r * (1 / (4 * (b : ℝ)^2)) := by
  by_cases hex : ∃ a m, Rule J a b m ∧ r = a + m*b
  · obtain ⟨a,m,ha,hr⟩ := hex
    have hs : {D ∈ through F r v | Merged F R J r b D} ⊆
        centerCase F R a b m v ∪ leafCase F R a b m v := by
      intro D hd
      obtain ⟨hd,c,n,hc,he,hstar⟩ := mem_filter.mp hd
      obtain ⟨rfl,rfl⟩ := ha.unique hc (hr.symm.trans he)
      exact hstar.mem_cases (mem_filter.mp hd).2
    have hmb := Nat.le_mul_of_pos_left b ha.many
    have hb := ha.positive
    have hap := hb.trans_le ha.smaller
    have he := envelope_bound ha h.hJ h.hA h.hB h.pos h.size
      (ih a (by omega) hap) (ih b (by omega) hb) v
    rw [← hr] at he
    exact (Nat.cast_le.mpr (card_le_card hs)).trans he
  · have he : {D ∈ through F r v | Merged F R J r b D} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro D hd
      obtain ⟨_,a,m,h1,h2,_⟩ := mem_filter.mp hd
      exact hex ⟨a,m,h1,h2⟩
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (cap_nonneg h.pos.le r) (by positivity)

theorem step (h : Setup F R K A B J) (hr : 0 < r)
    (ih : ∀ s < r, 0 < s → Good F R K A B s) (v : V) :
    ((through F r v).card : ℝ) ≤ cap K r := by
  let T := {D ∈ through F r v | ¬ ∃ b, Merged F R J r b D}
  let H (i : ℕ) := {D ∈ through F r v | Merged F R J r (i+1) D}
  have hs : through F r v ⊆ T ∪ (range r).biUnion H := by
    intro D hd
    by_cases hm : ∃ b, Merged F R J r b D
    · obtain ⟨b,hb⟩ := hm
      obtain ⟨a,m,ha,he,hstar⟩ := hb
      have := ha.positive
      have := ha.smaller
      have hi : b - 1 ∈ range r := mem_range.mpr (by omega)
      refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨b-1,hi,mem_filter.mpr ⟨hd,?_⟩⟩))
      rw [Nat.sub_add_cancel (show 1 ≤ b from ha.positive)]
      exact ⟨a,m,ha,he,hstar⟩
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hd,hm⟩))
  have h0 := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have h1 : ((through F r v).card : ℝ) ≤ T.card + ∑ i ∈ range r, ((H i).card : ℝ) := by
    exact_mod_cast h0
  have he (i : ℕ) (_ : i ∈ range r) :
      ((H i).card : ℝ) ≤ cap K r / 4 * (1 / ((i : ℝ) + 1)^2) := by
    apply (one_parameter (b := i+1) h v ih).trans
    rw [Nat.cast_add, Nat.cast_one, ← div_div ]
    exact le_of_eq (by ring)
  have hh := sum_le_sum he
  rw [← mul_sum] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (sum_inverse_square r)
    (div_nonneg (cap_nonneg h.pos.le r) (by norm_num)))
  have ht : (T.card : ℝ) ≤ cap K r / 2 := h.initial r hr v
  linarith only [h1,hu,ht]

theorem count (h : Setup F R K A B J) (hr : 0 < r) : Good F R K A B r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hh := step h hr ih
    exact ⟨hh,h.length r hr,h.uses r hr hh⟩

end Chvatal.Groups
