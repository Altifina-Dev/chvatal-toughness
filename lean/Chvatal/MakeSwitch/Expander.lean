import Chvatal.MakeSwitch.Patch
import Chvatal.MakeSwitch.Budget

/-!
# An accessed switch in a bipartite expanding patch

The order bound is expressed using binary logarithms. A starting vertex
outside the patch is permitted. The access is found in the ambient graph.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph Schedule

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {Z : Set V} {v : V}
  {D r : ℕ}

private lemma size_estimate {m h N l F : ℕ} (hr : 1 ≤ r)
    (hm : m ≤ r) (hh : h ≤ r) (hl : l ≤ r) (hn : N ≤ F * r ^ 3) :
    l + 4 + m * (2 * h + 2 * N + 1) ≤ (8 + 2 * F) * r ^ 4 := by
  have hr₄ : r ≤ r ^ 4 := Nat.le_self_pow (by decide) _
  have hr₂ : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right hr (by decide)
  calc
    _ ≤ r + 4 + r * (2 * r + 2 * (F * r ^ 3) + 1) :=
      Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul hm (by omega))
    _ ≤ _ := by nlinarith

/-- Order coefficient for the construction from an expanding patch. -/
def coefficient (D : ℕ) := 8 + 2 * factor D

theorem of_expander (hsub : H ≤ G) (inside : ∀ ⦃x y⦄, H.Adj x y → x ∈ Z)
    (color : V → Bool) (hc : ∀ ⦃x y⦄, H.Adj x y → color x ≠ color y)
    (hz : Z.Nonempty) (hD : 0 < D) (hexp : Expander G Z D)
    (hd : MinNeighbors H Z (branching D + 6))
    (hr : Nat.log 2 Z.ncard + 1 ≤ r) (near : ∀ z ∈ Z, ∃ p : G.Walk v z, p.length ≤ r) :
    ∃ S : AccessedSwitch G v, S.vertices.ncard ≤ coefficient D * r ^ 4 := by
  have hpow : Z.ncard < 2 ^ r := Nat.lt_pow_of_log_lt (by decide) hr
  obtain ⟨a, m, C, A, R, hg, hlen, hZ, hl, hA, hm⟩ :=
    patch_cycle hsub inside color hc hz (hd.mono (by omega)) hpow near
  have hR : Rim (C.mapLe hsub) m := ⟨R.cycle.mapLe hsub, by rw [Walk.length_mapLe, R.length]⟩
  have hm' : ∀ x, x ∈ A.support → x ∈ (C.mapLe hsub).support → x = a := by simpa using hm
  have hr' : 1 ≤ r := by omega
  have hC := R.length
  by_cases h4 : C.length = 4
  · obtain ⟨S, _, _, hS⟩ := of_four_cycle hR.cycle (by rw [Walk.length_mapLe, h4])
      (A.isPath_of_length_eq_dist hA) hm'
    refine ⟨S, hS.trans ?_⟩
    simpa [coefficient] using size_estimate (F := factor D) hr' (Nat.zero_le r)
      (Nat.zero_le r) hl (Nat.zero_le _)
  let h := max 1 (C.length / 8)
  have hh : 1 ≤ h := le_max_left _ _
  have hshort : 4 * h < C.length := by unfold h; omega
  have hlong : C.length ≤ 16 * h := by unfold h; omega
  let J := exponent D * h
  have hs : startBound D h ≤ 2 ^ J := initial_power D hh
  obtain ⟨N, hbig, hsmall, hN⟩ := stopping hD J Z.ncard
  obtain ⟨η, δ, hη, hδ, hcost, he, hcoll⟩ :=
    collision (m := m) hD hs (by omega) N
  obtain ⟨S, hS⟩ := of_ample hsub R hg hZ hd hA hm hh hshort (plan D J N)
    (initial_size D N hh) hbig (ample hexp hD hs hlong hsmall) hη hδ hcost he hcoll
  have ht := hN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
  exact ⟨S, hS.trans (size_estimate hr' (by omega) (by omega) hl ht)⟩

end Chvatal.MakeSwitch
