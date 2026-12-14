import Chvatal.Rotations.Omit

/-!
# Restriction to arcs carrying a given history

A family of arcs may be sparse only on small sets. We restrict it to
arcs whose tails have positive mass and count their heads before using
the energy inequality.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {J : Finset E} {f g : E → V} {t b d M : ℕ}

def Local (J : Finset E) (f g : E → V) (b M : ℕ) :=
  ∀ U : Finset V, U.card ≤ M → #{e ∈ J | f e ∈ U ∧ g e ∈ U} ≤ b*U.card

def fromSet (J : Finset E) (f : E → V) (U : Finset V) := {e ∈ J | f e ∈ U}

def reach (J : Finset E) (f g : E → V) (U : Finset V) :=
  (fromSet J f U).image g

lemma Bound.from_card (hf : Bound J f t) (U : Finset V) :
    (fromSet J f U).card ≤ t * U.card := by
  let F (v : V) := {e ∈ J | f e = v}
  have hh : fromSet J f U ⊆ U.biUnion F := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨he,rfl⟩⟩
  calc
    _ ≤ _ := (card_le_card hh).trans card_biUnion_le
    _ ≤ ∑ _v ∈ U, t := sum_le_sum fun v _ ↦ hf v
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

lemma Bound.reach_card (hf : Bound J f t) (g : E → V) (U : Finset V) :
    (reach J f g U).card ≤ t * U.card := card_image_le.trans (hf.from_card U)

lemma Local.restrict (h : Local J f g b M) (hf : Bound J f t)
    {U : Finset V} (hu : (1+t)*U.card ≤ M) :
    Sparse (fromSet J f U) f g b := by
  let T := U ∪ reach J f g U
  have ht : T.card ≤ M := by
    apply (card_union_le _ _).trans
    rw [add_mul,one_mul] at hu
    exact (Nat.add_le_add_left (hf.reach_card g U) _).trans hu
  intro X
  have hs : {e ∈ fromSet J f U | f e ∈ X ∧ g e ∈ X} ⊆
      {e ∈ J | f e ∈ X ∩ T ∧ g e ∈ X ∩ T} := by
    intro e he
    obtain ⟨hi,hx,hy⟩ := mem_filter.mp he
    obtain ⟨he,hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨he,mem_inter.mpr ⟨hx,mem_union_left _ hu⟩,
      mem_inter.mpr ⟨hy,mem_union_right _ (mem_image_of_mem g hi)⟩⟩
  exact ((card_le_card hs).trans (h _ ((card_le_card inter_subset_right).trans ht))).trans
    (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))

variable [Fintype V] {α ρ τ : ℝ} {x : V → ℝ}

noncomputable def active (x : V → ℝ) : Finset V := {v ∈ (univ : Finset V) | x v ≠ 0}

omit [DecidableEq E] in
lemma send_eq (J : Finset E) (f g : E → V) (x : V → ℝ) :
    send (fromSet J f (active x)) f g x = send J f g x := by
  funext v
  apply sum_subset (filter_subset_filter _ (filter_subset _ _))
  intro e he hn
  by_contra hx
  obtain ⟨he,hg⟩ := mem_filter.mp he
  exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨he,by simp [active,hx]⟩,hg⟩)

noncomputable def give (J : Finset E) (f g : E → V) (α : ℝ) (x : V → ℝ) (v : V) :=
  α * send J f g x v

lemma Local.contract (h : Local J f g b M) (hf : Bound J f t) (hg : Bound J g d)
    (hr : Rates t b d α ρ τ) (hx : (1+t)*(active x).card ≤ M) :
    4 * energy (give J f g α x) ≤ ρ^2 * energy x := by
  have hd : Bound J f d := fun v ↦ (hf v).trans hr.degree
  have hi : fromSet J f (active x) ⊆ J := filter_subset _ _
  have hs := sparse_energy (h.restrict hf hx) (hd.subset hi) (hg.subset hi) x
  rw [send_eq] at hs
  unfold give
  rw [energy_scale]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg α),
    mul_le_mul_of_nonneg_right hr.spread (energy_nonneg x)]

omit [DecidableEq E] in
lemma active_give (J : Finset E) (f g : E → V) (α : ℝ) (x : V → ℝ) :
    active (give J f g α x) ⊆ reach J f g (active x) := by
  intro v hv
  obtain ⟨_,hn⟩ := mem_filter.mp hv
  unfold give at hn
  rw [← send_eq] at hn
  by_contra he
  have hz : {e ∈ fromSet J f (active x) | g e = v} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e hi
    exact he (mem_image.mpr ⟨e,mem_filter.mp hi⟩)
  simp [send,hz] at hn

end Chvatal.Rotations
