import Chvatal.Rotations.Size

/-! # Charging discarded offers to sets of pivots -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V D : Type*} [DecidableEq V] {T : Finset D}
    {p : D → V} {w : D → ℝ} {a : ℝ} {R : Finset (V × V)}

lemma sum_groups (T : Finset D) (p : D → V) (w : D → ℝ) (X : Finset V) :
    ∑ i ∈ T with p i ∈ X, w i = ∑ v ∈ X, ∑ i ∈ T with p i = v, w i := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

lemma charge (h : ∀ v, ∑ i ∈ T with p i = v, w i ≤ a) (X : Finset V) :
    ∑ i ∈ T with p i ∈ X, w i ≤ X.card*a := by
  rw [sum_groups]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := X) (fun v _ ↦ h v))

def row (R : Finset (V × V)) (v : V) := ({e ∈ R | e.2 = v}).image Prod.fst

lemma mem_row {x v : V} : x ∈ row R v ↔ (x,v) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨y,z⟩,hi,rfl⟩ := mem_image.mp h
    obtain ⟨he,hz⟩ := mem_filter.mp hi
    exact hz ▸ he
  · intro h
    exact mem_image.mpr ⟨(x,v),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma row_card {d : ℕ} (h : Bound R Prod.snd d) (v : V) :
    (row R v).card ≤ d := card_image_le.trans (h v)

lemma sum_row (R : Finset (V × V)) (v : V) (x : V → ℝ) :
    ∑ u ∈ row R v, x u = send R Prod.fst Prod.snd x v := by
  exact sum_image (fun a ha b hb he ↦ Prod.ext he
    (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm))

lemma route {S : Finset D} {z : D → V} {x : V → ℝ} (hs : S ⊆ T)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i ∈ S, (p i,z i) ∈ R)
    (hx : ∀ v, ∑ i ∈ T with p i = v, w i = x v) (v : V) :
    ∑ i ∈ S with z i = v, w i ≤ send R Prod.fst Prod.snd x v := by
  have hh : {i ∈ S | z i = v} ⊆ {i ∈ T | p i ∈ row R v} := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs hi,mem_row.mpr (he ▸ hz i hi)⟩
  apply (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ ↦ hw i)).trans_eq
  rw [sum_groups,← sum_row]
  exact sum_congr rfl fun u _ ↦ hx u

end Chvatal.Rotations
