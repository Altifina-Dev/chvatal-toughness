import Chvatal.Cells.Growth
import Chvatal.Cells.Scales

/-!
# Charging shallow marks to the centers

A mark and its distinct connectors form a block. The blocks are
disjoint. The weight of a center is the sum of the weights of marks
in its shallow neighborhood. A vertex seen from several centers can
be counted more than once in these sums.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

variable {I V : Type*} [Fintype I]

/-- A bound at each point gives a bound for the sum of all the
intersection sizes. -/
theorem sum_inter (B : I → Finset V) (X : Finset V) {b : ℝ}
    (h : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ b) :
    ∑ i, ((X ∩ B i).card : ℝ) ≤ X.card * b := by
  have he (i) : ((X ∩ B i).card : ℝ) = ∑ v ∈ X, if v ∈ B i then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter]
  rw [sum_congr rfl (fun i _ => he i), sum_comm]
  refine (sum_le_card_nsmul X _ b ?_).trans_eq (nsmul_eq_mul _ _)
  intro v _
  rw [← sum_filter]
  simpa using h v

theorem support_le (x : I → ℕ) :
    ((univ.filter fun i => (x i : ℝ) ≠ 0).card : ℝ) ≤ ∑ i, (x i : ℝ) := by
  let S := univ.filter fun i => (x i : ℝ) ≠ 0
  have hs : ∑ _ ∈ S, (1 : ℝ) ≤ ∑ i ∈ S, (x i : ℝ) := by
    refine sum_le_sum ?_
    intro i hi
    have hh : x i ≠ 0 := by exact_mod_cast (mem_filter.mp hi).2
    exact_mod_cast (show 1 ≤ x i from Nat.pos_of_ne_zero hh)
  simpa [S] using hs.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => Nat.cast_nonneg _))

namespace Links

variable {G : SimpleGraph V} {R Z : Set V} {d : ℕ} (L : Links G R Z d)

def block (v : R) : Finset V :=
  insert v.val (univ.image fun i : Fin d => (L.connector (v, i)).val)

theorem block_card (v : R) : (L.block v).card ≤ d + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1 |>.trans ?_)
  simp

theorem block_unique (hd : Disjoint R Z) {x y : R} {v : V}
    (hx : v ∈ L.block x) (hy : v ∈ L.block y) : x = y := by
  rcases mem_insert.mp hx with rfl | hx
  · rcases mem_insert.mp hy with h | hy
    · exact Subtype.ext h
    · obtain ⟨i, _, hi⟩ := mem_image.mp hy
      exact (hd.ne_of_mem x.2 (L.connector (y, i)).2 hi.symm).elim
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hy with h | hy
    · exact (hd.ne_of_mem y.2 (L.connector (x, i)).2 h.symm).elim
    · obtain ⟨j, _, hj⟩ := mem_image.mp hy
      exact (Prod.mk.inj (L.connector.injective (Subtype.ext hj))).1.symm

variable [Fintype V]

def covered (r : ℕ) (x : R) : Finset V := (L.ball x r).biUnion L.block

def shallow (r : ℕ) (C : Finset R) : Finset R := C.biUnion fun x => L.ball x r

def markWeight (B : Finset V) (x : R) : ℝ := ((L.block x ∩ B).card : ℝ)

def centerWeight (r : ℕ) (B : Finset V) (x : R) : ℝ := ((L.covered r x ∩ B).card : ℝ)

omit [Fintype V] in
theorem weight_sum (hd : Disjoint R Z) (B : Finset V) (X : Finset R) :
    ∑ y ∈ X, L.markWeight B y = (((X.biUnion L.block) ∩ B).card : ℝ) := by
  let T (y : R) := L.block y ∩ B
  have he : X.biUnion T = X.biUnion L.block ∩ B := by
    ext v
    simp only [T, mem_biUnion, mem_inter, ← and_assoc, exists_and_right]
  have hh : (↑X : Set R).PairwiseDisjoint T := by
    intro x _ y _ hxy
    exact disjoint_left.mpr fun _ hv hv' =>
      hxy (L.block_unique hd (mem_inter.mp hv).1 (mem_inter.mp hv').1)
  rw [← he, card_biUnion hh, Nat.cast_sum]
  rfl

theorem weight_bound (hd : Disjoint R Z) (B : Finset V) (r : ℕ) (C : Finset R) :
    ∑ y ∈ L.shallow r C, L.markWeight B y ≤ ∑ x ∈ C, L.centerWeight r B x := by
  let T (x : R) := L.covered r x ∩ B
  have he : C.biUnion T = (L.shallow r C).biUnion L.block ∩ B := by
    ext v
    simp only [T, covered, shallow, biUnion_biUnion, mem_biUnion, mem_inter,
      ← and_assoc, exists_and_right]
  rw [L.weight_sum hd, ← he]
  refine (Nat.cast_le.mpr card_biUnion_le).trans_eq ?_
  rw [Nat.cast_sum]
  rfl

theorem covered_card {r : ℕ} {u : ℝ} (hb : ∀ x, ((L.ball x r).card : ℝ) ≤ u)
    (x : R) : ((L.covered r x).card : ℝ) ≤ u * ((d : ℝ) + 1) := by
  have h : (L.covered r x).card ≤ (L.ball x r).card * (d + 1) :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun y _ => L.block_card y))
  exact le_trans (by exact_mod_cast h :
    ((L.covered r x).card : ℝ) ≤ (L.ball x r).card * ((d : ℝ) + 1))
    (mul_le_mul_of_nonneg_right (hb x) (by positivity))

theorem covered_multiplicity (hd : Disjoint R Z) {r : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hb : ∀ x, ((L.ball x r).card : ℝ) ≤ u) (v : V) :
    ((univ.filter fun x => v ∈ L.covered r x).card : ℝ) ≤ u := by
  by_cases hv : ∃ y, v ∈ L.block y
  · obtain ⟨y, hy⟩ := hv
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb y)
    intro x hx
    obtain ⟨z, hz, hz'⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    rw [L.block_unique hd hy hz']
    exact L.symm hz
  · have he : (univ.filter fun x => v ∈ L.covered r x) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro x hx
      obtain ⟨z, _, hz⟩ := mem_biUnion.mp (mem_filter.mp hx).2
      exact hv ⟨z, hz⟩
    simpa [he] using hu

/-- The centers with small total shallow weight in every member of B. -/
theorem centers_of_growth {s : ℝ} (hd : Disjoint R Z)
    (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    (hd' : (d : ℝ) + 1 ≤ s ^ (0.045 : ℝ)) (B : I → Finset V)
    (hb : ∀ i, ((B i).card : ℝ) ≤ s ^ (20 : ℝ))
    (hb' : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ s ^ (20 : ℝ))
    {j₀ j₁ j₂ : ℕ}
    (hq : ∀ x, ((L.ball x j₀).card : ℝ) ≤ s ^ (2.255 : ℝ))
    (he : ∀ x, s ^ (5.0045 : ℝ) ≤ ((L.ball x j₁).card : ℝ))
    (he' : ∀ x, ((L.ball x j₁).card : ℝ) ≤ s ^ (5.01 : ℝ))
    (hr : ∀ x, ((L.ball x j₂).card : ℝ) ≤ s ^ (4.955 : ℝ)) :
    ∃ C : Finset R, (∀ x ∈ C, ∀ y ∈ C, y ∈ L.ball x j₀ → x = y) ∧
      (∀ y, ∃ x ∈ L.ball y j₁, x ∈ C) ∧
      ∀ i, ∑ y ∈ L.shallow j₂ C, L.markWeight (B i) y ≤ s ^ (19.97 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  let w (i : I) := L.centerWeight j₂ (B i)
  have hc (x) : ((L.covered j₂ x).card : ℝ) ≤ s ^ (5 : ℝ) := by
    refine (L.covered_card hr x).trans ?_
    refine (mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp, show (4.955 : ℝ) + 0.045 = 5 by norm_num]
  have hw (i x) : w i x ≤ s ^ (5 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hc x)
  have hw₁ (i) : ∑ x, w i x ≤ s ^ (24.955 : ℝ) := by
    have hh := sum_inter _ (B i) (L.covered_multiplicity hd (by positivity) hr)
    simp_rw [inter_comm (B i)] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right (hb i) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hp, show (20 : ℝ) + 4.955 = 24.955 by norm_num]
  have hw₂ (i) : ((support (w i)).card : ℝ) ≤ s ^ (25 : ℝ) :=
    (support_le (fun x => (L.covered j₂ x ∩ B i).card)).trans
      ((hw₁ i).trans (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)))
  have hw₃ (x) : ((univ.filter fun i => w i x ≠ 0).card : ℝ) ≤ s ^ (25 : ℝ) := by
    refine (support_le (fun i => (L.covered j₂ x ∩ B i).card)).trans ?_
    refine (sum_inter B _ hb').trans ((mul_le_mul_of_nonneg_right (hc x) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hp, show (5 : ℝ) + 20 = 25 by norm_num]
  obtain ⟨C, h₀, h₁, h₂⟩ := centers_scaled (fun x => L.ball x j₀) (fun x => L.ball x j₁) w
    hs h (fun _ _ => L.symm) (fun _ _ => L.symm) hq he he'
    (fun _ _ => Nat.cast_nonneg _) hw hw₁ hw₂ hw₃
  exact ⟨C, h₀, h₁, fun i => (L.weight_bound hd (B i) _ _).trans (h₂ i).le⟩

end Links

end Chvatal.Cells
