import Chvatal.Access.Regions
import Chvatal.Access.Growth
import Chvatal.Access.Asymptotic

/-!
# Disjoint switches from rooted trees and 411 trees through the exits

This is Lemma 9.4. The threshold is chosen before the graph, the level
count, the patches and the trees. The degree assumptions on the factor
are only the upper bound and the stated supply of exit neighbors.
Neither parity of the factor degree nor the particular formulas for
the positive fractions are needed here.
-/

namespace Chvatal

open SimpleGraph Access Access.Scales Access.Levels MakeSwitch

universe u v w

lemma Access.Scales.options_le (a : ℝ) (f i : ℕ) {n : ℕ}
    (h : (second a f i : ℝ) ^ (1 / 100000000 : ℝ) ≤ n) :
    options (rate a f) i ≤ n := by
  rw [options, rate, scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show (1 / 1000000000000 : ℝ) * (↑(10000 : ℕ) : ℝ) = 1 / 100000000 by norm_num]
  exact Nat.floor_le_of_le h

/-- Number levels from zero. The order and leaf scales are respectively
order f i and second (1/(1000*C)) f i. Each output Supply proves the
switch and access disjointness and provides the enlarged subcubic trees,
their exit leaves, and the precise intersection of any two trees. -/
theorem supply_switches {C : ℕ} (hC : 0 < C) {β γ ξ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hξ : 0 < ξ) :
    ∃ n : ℕ, ∀ f : ℕ, n ≤ f → ∀ {V : Type u} [Fintype V] {I : Type v} [Fintype I]
      {K : Type w} {G F : SimpleGraph V} {rank : V → ℕ} {S T E : Set V} {l : ℕ}
      {lev : I → ℕ} (W : I → Rooted G) (D : Reserved G E (Fin 411)),
      Regions G S T rank l K ⌈γ * f⌉₊ f (order f) β →
      Disjoint S T → Disjoint S E → F ≤ G →
      (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ j, ∀ x ∈ S, ξ * f ≤ ((F.neighborSet x ∩ D.targets j).ncard : ℝ)) →
      (∀ b, Disjoint (W b).tree.verts (S ∪ T ∪ E)) →
      (Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts) →
      (∀ b, ∀ x ∈ (W b).leaves, rank x = lev b) → (∀ b, lev b < l) →
      (∀ b, (second (1/(1000*C)) f (lev b) : ℝ) ^ (1 / 100000000 : ℝ) ≤
        (W b).leaves.ncard) → Nonempty (Supply W S T D F) := by
  let a := 1 / (1000 * (C : ℝ))
  obtain ⟨d, hd, he⟩ := reciprocal (β*γ) (by positivity)
  obtain ⟨k, _, hk⟩ := reciprocal (ξ/2) (by positivity)
  obtain ⟨n, hn⟩ := Scales.uniform d k (Fintype.card (Fin 411)) (show 0 < a by unfold a; positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ξ)
  refine ⟨n + m + threshold (4*d), ?_⟩
  intro f hf V _ I _ K G F rank S T E l lev W D R st se sub degree many avoid disj level levels size
  have ht : threshold (4*d) ≤ f := by omega
  have h4 : 4 ≤ ξ * f := by
    rw [mul_comm]
    exact (div_le_iff₀ hξ).mp (hm.le.trans (by exact_mod_cast (show m ≤ f by omega)))
  obtain ⟨P, ⟨L⟩⟩ := R.restrict hβ he (Nat.le_ceil _)
  have hc := hn f (by omega)
  exact supply (r := rate a f) W D P L hd ht st se sub degree
    (fun j x hx ↦ exit_count hk h4 (many j x hx))
    (fun b ↦ (avoid b).mono_right Set.subset_union_left) disj level levels
    (fun b ↦ options_le a f _ (size b))
    (order_mono ((threshold_pos (by positivity)).trans_le ht))
    (fun i _ ↦ (hc i).1) (fun i _ ↦ rate_growth i) (fun i _ ↦ (hc i).2)

end Chvatal
