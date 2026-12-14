import Chvatal.Cells.Uniform
import Chvatal.Cells.Estimates
import Chvatal.Cells.Charges

/-!
# Sampling the marks

Simultaneously keep the required fraction of every matching, hit every
indexed list twice and obey every ball bound. The assumptions on the
matching family are the incidence and length conclusions of the cut
argument. The bounds on all weights and their supports follow from the
original paths and balls.
-/

noncomputable section

namespace Chvatal.Cells

open LocalLemma Finset Draw Join.Sample
open scoped Classical

variable {V I X : Type*} [Fintype V] [Fintype I] [Fintype X] {F : SimpleGraph V}
    {R Z : Set V} {d s k K : ℕ} {L : Links F R Z d} {B : I → Finset V}

namespace Links.Division

variable (A : L.Division s B)

omit [Fintype I] in
theorem weight_support (i : I) :
    ((Cells.support (A.cost i)).card : ℝ) ≤ ∑ x, A.cost i x := by
  let T := Cells.support (A.cost i)
  have he : (T.card : ℝ) = ∑ _ ∈ T, (1 : ℝ) := by simp
  refine he.le.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ T) (fun _ _ _ => Nat.cast_nonneg _)))
  intro x hx
  have hh : A.cost i x ≠ 0 := (mem_filter.mp hx).2
  unfold cost at hh ⊢
  have hm := Nat.pos_of_ne_zero (show (A.charge x ∩ B i).card ≠ 0 from
    fun h => hh (by rw [h, Nat.cast_zero]))
  exact_mod_cast hm

theorem weight_incidence (hs : 1 ≤ s)
    (hcharge : ∀ x, ((A.charge x).card : ℝ) ≤ (s : ℝ) ^ (0.05 : ℝ))
    (hball : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) (x : R) :
    ((univ.filter fun i => A.cost i x ≠ 0).card : ℝ) ≤ (s : ℝ) ^ (121 : ℝ) := by
  let H := fun v => univ.filter fun i => v ∈ B i
  have hsub : (univ.filter fun i => A.cost i x ≠ 0) ⊆ (A.charge x).biUnion H := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have hm : 0 < (A.charge x ∩ B i).card :=
      Nat.pos_of_ne_zero (fun h => hh (by simp [cost, h]))
    obtain ⟨v, hv⟩ := card_pos.mp hm
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr
      ⟨mem_univ _, (mem_inter.mp hv).2⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun v _ => hball v)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hcharge x) (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) (by norm_num)

omit [Fintype I] [Fintype V] in
theorem draw_list (e : X → Fin (s ^ 6) ↪ R)
    (hfreq : ∀ v, {u | ∃ j, e u j = v}.ncard ≤ K * s ^ 120)
    (hK : K ≤ s) (v : R) :
    ((testsAt (fun u => univ.map (e u)) v).card : ℝ) ≤ (s : ℝ) ^ (121 : ℝ) := by
  have he : (↑(testsAt (fun u => univ.map (e u)) v) : Set X) =
      {u | ∃ j, e u j = v} := by
    ext u
    simp [testsAt]
  have hc := (hfreq v).trans (Nat.mul_le_mul_right _ hK)
  rw [← he, Set.ncard_coe_finset, ← pow_succ'] at hc
  rw [show (121 : ℝ) = ((121 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast hc

theorem draw (hs : 1 ≤ s) (h : 1000000 ≤ (s : ℝ) ^ (0.0001 : ℝ))
    (hdis : Disjoint R Z)
    (hcharge : ∀ x, ((A.charge x).card : ℝ) ≤ (s : ℝ) ^ (0.05 : ℝ))
    (hvol : ∀ i, ((B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ))
    (hball : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ))
    (e : X → Fin (s ^ 6) ↪ R)
    (hfreq : ∀ v, {u | ∃ j, e u j = v}.ncard ≤ K * s ^ 120) (hK : K ≤ s)
    {W : Finset (Finset (R × R))} (hW : Bundle k (rate (probability s) / 2) W)
    (hk : (s : ℝ) ^ (0.3 : ℝ) ≤ k) :
    ∃ U : Finset R,
      (∀ M ∈ W, probability s ^ 2 / 2 * M.card ≤ ((Join.Sample.retain M U).card : ℝ)) ∧
      (∀ u, 2 ≤ {j | e u j ∈ U}.ncard) ∧
      ∀ i, ∑ v ∈ U, A.cost i v ≤ (s : ℝ) ^ (19.97 : ℝ) := by
  let S := fun u => univ.map (e u)
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨hp, hp'⟩ := probability_bounds hs'
  have hv := (value_small hs' h).2
  have hks := (length_small hs' h hk).2.trans hv
  have hcard (u : X) : ((S u).card : ℝ) = (s : ℝ) ^ (6 : ℝ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp [S]
  have hweight (i : I) (v : R) : A.cost i v ≤ (s : ℝ) ^ (0.05 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hcharge v)
  have ht (i : I) := A.cost_bound hdis (hvol i)
  obtain ⟨U, hU, hU', hw⟩ := simultaneous W hp hp' hW hks (tail_small hs' h hk) S A.cost
    (by positivity : 0 < (s : ℝ) ^ (0.05 : ℝ)) (show 0 ≤ value s from (Real.exp_pos _).le) hv
    (fun u => by rw [hcard]; exact two_hits hs' h)
    (fun u => (length_small hs' h (by rw [hcard]; exact
      Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))).2)
    (fun _ _ => Nat.cast_nonneg _) hweight
    (fun i => weighted_small hs' h (ht i) ((A.weight_support i).trans (ht i)))
    (fun v => Draw.charge_small hs' h (draw_list e hfreq hK v)
      (A.weight_incidence hs hcharge hball v))
  refine ⟨U, hU, fun u => ?_, hw⟩
  have he : (↑(S u ∩ U) : Set R) ⊆ e u '' {j | e u j ∈ U} := by
    intro v hv
    obtain ⟨hv, hv'⟩ := mem_inter.mp hv
    obtain ⟨j, _, rfl⟩ := mem_map.mp hv
    exact ⟨j, hv', rfl⟩
  have hh := (Set.ncard_le_ncard he).trans Set.ncard_image_le
  rw [Set.ncard_coe_finset] at hh
  exact (hU' u).trans hh

end Links.Division

end Chvatal.Cells
