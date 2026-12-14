import Chvatal.MakeSwitch.Expander
import Chvatal.MakeSwitch.Density

/-!
# From a bounded degree ratio to a switch

The induced density maximum gives both minimum degree and a lower bound
on the number of crossing edges. Charging each vertex on the far side of
the cut at most t times supplies the vertex expansion used in the search.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph Schedule Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {U Z : Set V} {d t : ℕ}

private lemma arcs_restrict {Y W : Set V} (hs : Y ⊆ W)
    (hn : ∀ z ∈ W, z ∉ Y → H.neighborSet z ∩ U = ∅) : arcs H Y U = arcs H W U := by
  refine sum_subset (Set.toFinset_subset_toFinset.mpr hs) ?_
  intro z hz hy
  rw [hn z (Set.mem_toFinset.mp hz) (fun h ↦ hy (Set.mem_toFinset.mpr h)), Set.ncard_empty]

private lemma arcs_max (hsub : H ≤ G) (hi : ∀ x, (G.neighborSet x).ncard ≤ t) (Y U : Set V) :
    arcs H Y U ≤ t * Y.ncard := by
  rw [Set.ncard_eq_toFinset_card', mul_comm t, ← smul_eq_mul, ← sum_const]
  unfold arcs
  exact sum_le_sum fun z _ ↦ le_trans
    (Set.ncard_le_ncard (show H.neighborSet z ∩ U ⊆ G.neighborSet z from fun _ h ↦ hsub h.1))
    (hi z)

lemma arcs_bound (hsub : H ≤ G) (hi : ∀ x, (G.neighborSet x).ncard ≤ t) (hu : U ⊆ Z) :
    arcs H U (Z \ U) ≤ t * ((step G Z U).ncard - U.ncard) := by
  let Y := step G Z U \ U
  have hY : Y ⊆ Z \ U := fun _ h ↦ ⟨h.1.1, h.2⟩
  have he : arcs H Y U = arcs H (Z \ U) U := by
    apply arcs_restrict hY
    intro z hz hn
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ hn ?_
    exact ⟨⟨hz.1, .inr ⟨y, hy.2, (hsub hy.1).symm⟩⟩, hz.2⟩
  have hs : U ⊆ step G Z U := fun _ h ↦ ⟨hu h, .inl h⟩
  have hn : Y.ncard = (step G Z U).ncard - U.ncard := Set.ncard_sdiff' hs
  rw [arcs_symm, ← he, ← hn]
  exact arcs_max hsub hi _ _

/-- Denominator in the estimate for the closed neighborhood. -/
def denominator (d : ℕ) := 12544 * d

lemma Densest.expander (hm : Densest H Z) (ht : (t : ℝ) ≤ 8 * d * score H Z)
    (ht₀ : 0 < t) (hsub : H ≤ G) (hi : ∀ x, (G.neighborSet x).ncard ≤ t) :
    Expander G Z (denominator d) := by
  intro U hu hn hhalf
  have h₁ := hm.cut ht hu hn hhalf
  have h₂ := arcs_bound hsub hi hu
  apply Nat.le_of_mul_le_mul_right _ ht₀
  calc
    _ = 4 * (t * U.ncard) := by ring
    _ ≤ 4 * (3136 * d * (band U.ncard + 1) ^ 2 * arcs H U (Z \ U)) := Nat.mul_le_mul_left _ h₁
    _ ≤ 4 * (3136 * d * (band U.ncard + 1) ^ 2 *
        (t * ((step G Z U).ncard - U.ncard))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
    _ = _ := by unfold divisor denominator; ring

/-- A sufficient degree threshold. Its size plays no role in the order
bound beyond depending only on the ratio d. -/
def threshold (d : ℕ) := 16 * d * (branching (denominator d) + 6)

lemma threshold_pos (hd : 0 < d) : 0 < threshold d := by
  unfold threshold
  positivity

/-- An integral bounded-ratio form of Lemma 9.1. -/
theorem of_degree_ratio (G : SimpleGraph V) (v : V) (hd : 0 < d) (ht : threshold d ≤ t)
    (lo : ∀ x, t ≤ d * (G.neighborSet x).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ t) :
    ∃ S : AccessedSwitch G v, S.vertices.ncard ≤
      coefficient (denominator d) * (Nat.log 2 (Fintype.card V) + 1) ^ 4 := by
  let r := Nat.log 2 (Fintype.card V) + 1
  have hr : Fintype.card V < 2 ^ r := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨W, c, hw, hnear, dense⟩ := dense_ball v hr lo
  obtain ⟨Z, hz, hn, hm, hρ⟩ := exists_densest hw dense
  let F := crossing G c
  let H := withinSet F Z
  have hsub : F ≤ G := fun _ _ e ↦ e.1
  have hHG : H ≤ G := fun _ _ e ↦ e.1.1
  have he := hm.expander hρ ((threshold_pos hd).trans_le ht) hsub hi
  have hmin : MinNeighbors H Z (branching (denominator d) + 6) := by
    intro x hx
    have h := ht.trans (hm.degree hρ x hx)
    change _ ≤ ((withinSet F Z).neighborSet x ∩ Z).ncard
    rw [withinSet_neighbors F hx]
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have hc : Z.ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  exact of_expander hHG (fun _ _ e ↦ e.2.1) c (fun _ _ e ↦ e.1.2) hn
    (by unfold denominator; positivity) he hmin (Nat.succ_le_succ (Nat.log_mono_right hc))
    (fun z hz' ↦ hnear (hz hz'))

end Chvatal.MakeSwitch
