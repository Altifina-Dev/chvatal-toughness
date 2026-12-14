import Chvatal.Cuts.Merge

/-!
# Counting distinct outside labels

Each surviving group either pays for its size from the boundary or
reaches sufficiently many labels outside. Those labels must have been
deleted or discarded. Summing this one inequality accounts for both
tested and untested groups.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} [Finite V] {T H : SimpleGraph V} {Y Z : Set V} {r J : ℕ}
    {F : Family V} {R : Lists V} {S L : Finset (Set V)}

noncomputable def reaches (T : SimpleGraph V) (R : Lists V) (Y Z U : Set V) :=
  (R (cost T U) U \ U) ∩ (Z ∪ Y)

theorem count_reached (hs : Collection T F Y S)
    (hin : ∀ U ∈ L, U ⊆ R (cost T U) U)
    (hd : ∀ U ∈ L, ∀ W ∈ L, U ≠ W → Disjoint (R (cost T U) U) (R (cost T W) W)) :
    ∑ U ∈ L, (reaches T R Y Z U).ncard ≤ Z.ncard + (bag (S \ L)).ncard := by
  let E := reaches T R Y Z
  have he : (L : Set (Set V)).PairwiseDisjoint E := by
    intro U hu W hw hn
    exact Set.disjoint_left.mpr fun _ h h' ↦ Set.disjoint_left.mp (hd U hu W hw hn) h.1.1 h'.1.1
  have hu : ⋃ U ∈ L, E U ⊆ Z ∪ bag (S \ L) := by
    intro x hx
    obtain ⟨U,hu⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hu,⟨⟨hxu,hx'⟩,hz|hy⟩⟩ := Set.mem_iUnion.mp hu
    · exact .inl hz
    rw [← hs.1] at hy
    obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hw,hxw⟩ := Set.mem_iUnion.mp hw
    have hn : W ∉ L := by
      intro hwl
      have hne : U ≠ W := fun e ↦ hx' (e.symm ▸ hxw)
      exact Set.disjoint_left.mp (hd U hu W hwl hne) hxu (hin _ hwl hxw)
    exact .inr (sub_bag (mem_sdiff.mpr ⟨hw,hn⟩) hxw)
  have hh := L.finite_toSet.ncard_biUnion (fun U _ ↦ (E U).toFinite) he
  rw [finsum_mem_eq_finite_toFinset_sum _ L.finite_toSet] at hh
  have hc : (⋃ U ∈ L, E U).ncard = ∑ U ∈ L, (E U).ncard := by simpa using hh
  exact hc.symm.le.trans ((Set.ncard_le_ncard hu).trans (Set.ncard_union_le _ _))

theorem discarded (hg : Generated T r J F R) (ht : T.Connected)
    (hs : Collection T F Y S)
    (hb : J * ∑ U ∈ S \ L, cost T U ≤ 2 * cost T Y) :
    J * (bag (S \ L)).ncard ≤ 4 * r * cost T Y := by
  have hw (U) (hu : U ∈ S \ L) : U.ncard ≤ 2*r*cost T U := by
    have hh := ((hg _ _).mp (hs.2.2 _ (mem_sdiff.mp hu).1)).1.1
    exact size_le_cost ht (hh.proper ht) (fun C ↦ (hh C).1)
  have he := sum_le_sum hw
  rw [← mul_sum, ← (hs.2.1.mono (show S \ L ⊆ S from sdiff_subset)).size_bag] at he
  apply (Nat.mul_le_mul_left J he).trans
  rw [mul_left_comm J]
  exact (Nat.mul_le_mul_left _ hb).trans_eq (by ring)

theorem scale_bound (hg : Generated T r J F R) (ht : T.Connected)
    (hy : Slice H r Z Y) (hle : T ≤ H) (hj : 0 < J)
    (hin : ∀ a U, U ∈ F a → U ⊆ R a U)
    {τ κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (h : ∀ U ⊆ Y, U ∈ F (cost T U) →
      (U.ncard : ℝ) ≤ τ * cost T U + κ * (reaches T R Y Z U).ncard) :
    (Y.ncard : ℝ) ≤ τ * cost T Y + κ * Z.ncard +
      (1+κ) * (4 * r * (cost T Y : ℝ) / J) := by
  obtain ⟨S,L,hs,hl,hd,hb⟩ := merge_slice hg ht hy hle
  have he := count_reached (Z := Z) hs (fun U hu ↦ hin _ U (hs.2.2 _ (hl hu))) hd
  let D := bag (S \ L)
  have he' : (∑ U ∈ L, ((reaches T R Y Z U).ncard : ℝ)) ≤ Z.ncard + (D.ncard : ℝ) := by
    exact_mod_cast he
  have hc : ∑ U ∈ L, cost T U ≤ cost T Y := by
    rw [← hs.1, hs.2.1.cost_bag]
    exact sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ ↦ Nat.zero_le _)
  have hc' : (∑ U ∈ L, (cost T U : ℝ)) ≤ cost T Y := by exact_mod_cast hc
  have hm : D.ncard + ∑ U ∈ L, U.ncard = Y.ncard := by
    unfold D
    rw [(hs.2.1.mono (show S \ L ⊆ S from sdiff_subset)).size_bag, sum_sdiff hl,
      ← hs.2.1.size_bag,hs.1]
  have hm' : (D.ncard : ℝ) + ∑ U ∈ L, (U.ncard : ℝ) = Y.ncard := by exact_mod_cast hm
  have hb' : (D.ncard : ℝ) ≤ 4 * r * (cost T Y : ℝ) / J := by
    rw [le_div_iff₀ (by exact_mod_cast hj),mul_comm]
    exact_mod_cast discarded hg ht hs hb
  have hu (U) (hU : U ∈ L) := h U ((sub_bag (hl hU)).trans hs.1.subset) (hs.2.2 _ (hl hU))
  have hh := sum_le_sum hu
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  linarith only [hm',hh,mul_le_mul_of_nonneg_left hc' hτ,mul_le_mul_of_nonneg_left he' hκ,
    mul_le_mul_of_nonneg_left hb' (show 0 ≤ 1 + κ by linarith)]

end Chvatal.Cuts
