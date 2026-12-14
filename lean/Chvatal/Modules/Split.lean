import Chvatal.Modules.Potential

/-!
# Splits witnessed by toughness or by a power bound

Use the components of a deletion as the children of a split.
Each is strictly smaller than the parent, and distinct children
are disjoint with no edges between them.
-/

namespace Chvatal.Modules

open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}

lemma small_except (G : SimpleGraph V) {n : ℕ} (hn : Nat.card V ≤ n) :
    ExceptLargest {C : G.ConnectedComponent | 2 * C.supp.ncard ≤ n} := by
  constructor
  · apply Set.ncard_le_one_iff_subsingleton.mpr
    intro C hc D hd
    by_contra he
    have hh := Set.ncard_le_ncard (Set.subset_univ (C.supp ∪ D.supp))
    have hj : Disjoint C.supp D.supp := Set.disjoint_left.mpr
      fun _ hx hy ↦ he (ConnectedComponent.eq_of_common_vertex hx hy)
    rw [Set.ncard_union_eq hj, Set.ncard_univ] at hh
    change ¬ 2 * C.supp.ncard ≤ n at hc
    change ¬ 2 * D.supp.ncard ≤ n at hd
    omega
  · intro C hc D
    by_cases h : C = D
    · exact h ▸ le_refl _
    have hh := Set.ncard_le_ncard (Set.subset_univ (C.supp ∪ D.supp))
    have hj : Disjoint C.supp D.supp := Set.disjoint_left.mpr
      fun _ hx hy ↦ h (ConnectedComponent.eq_of_common_vertex hx hy)
    rw [Set.ncard_union_eq hj, Set.ncard_univ] at hh
    change ¬ 2 * C.supp.ncard ≤ n at hc
    omega

lemma sum_sizes [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, C.supp.ncard = Nat.card V := by
  have hh := Cuts.card_together (Set.univ : Set G.ConnectedComponent)
  have he : Cuts.together (Set.univ : Set G.ConnectedComponent) = Set.univ := by
    ext x
    simp [Cuts.mem_together]
  rw [he, Set.ncard_univ] at hh
  simpa using hh.symm

lemma power_of_charge (h : ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
    (∑ C ∈ (Set.univ : Set (G.induce Sᶜ).ConnectedComponent).toFinite.toFinset,
      charge (Nat.card V) C.supp.ncard) ≤ (S.ncard : ℝ)) : Power G (3/4) 1 := by
  intro S
  rw [one_mul]
  let J := G.induce Sᶜ
  by_cases hn : 2 ≤ Nat.card J.ConnectedComponent
  · let B := {C : J.ConnectedComponent | 2 * C.supp.ncard ≤ Nat.card V}
    have hs : Nat.card ↥(Sᶜ : Set V) ≤ Nat.card V :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine ⟨B, small_except J hs, le_trans ?_ (h S hn)⟩
    have he : ∀ C ∈ B.toFinite.toFinset,
        (C.supp.ncard : ℝ)^(3/4 : ℝ) = charge (Nat.card V) C.supp.ncard := by
      intro C hc
      have hh : C ∈ B := (Set.Finite.mem_toFinset _).mp hc
      change 2 * C.supp.ncard ≤ Nat.card V at hh
      exact (ite_eq_left hh).symm
    rw [sum_congr rfl he]
    apply sum_le_sum_of_subset_of_nonneg
    · intro C _
      simp
    · exact fun C _ _ ↦ charge_nonneg _ _
  · refine ⟨∅, ⟨?_, ?_⟩, by simp⟩
    · rw [Set.compl_empty, Set.ncard_univ]
      exact Nat.le_of_not_gt hn
    · intro C _ D
      have hs : (Set.univ : Set J.ConnectedComponent).ncard ≤ 1 := by
        rw [Set.ncard_univ]
        exact Nat.le_of_not_gt hn
      have he : C = D := Set.ncard_le_one_iff_subsingleton.mp hs (Set.mem_univ _) (Set.mem_univ _)
      rw [he]

def CanSplit (G : SimpleGraph V) (w : ℕ → ℝ) : Prop :=
  ∃ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent ∧
    w (Nat.card V) ≤ ∑ C ∈ (Set.univ : Set (G.induce Sᶜ).ConnectedComponent).toFinite.toFinset,
      w C.supp.ncard

lemma split_order (G : SimpleGraph V) (S : Set V)
    [Fintype (G.induce Sᶜ).ConnectedComponent] :
    Nat.card V = S.ncard + ∑ C : (G.induce Sᶜ).ConnectedComponent, C.supp.ncard := by
  rw [sum_sizes, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]

theorem split_module (h : ¬ (Tough G t ∧ Power G (3/4) 1)) (hn : 16^4 ≤ Nat.card V) :
    CanSplit G (potential t) := by
  by_cases ht : Tough G t
  · have hh : ¬ ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
        (∑ C ∈ (Set.univ : Set (G.induce Sᶜ).ConnectedComponent).toFinite.toFinset,
          charge (Nat.card V) C.supp.ncard) ≤ (S.ncard : ℝ) :=
      fun hp ↦ h ⟨ht, power_of_charge hp⟩
    push Not at hh
    obtain ⟨S, hS, hvol⟩ := hh
    let := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
    refine ⟨S, hS, ?_⟩
    have hh' : (S.ncard : ℝ) ≤
        ∑ C : (G.induce Sᶜ).ConnectedComponent, charge (Nat.card V) C.supp.ncard := by
      simpa using hvol.le
    simpa using potential_split hn (fun C : (G.induce Sᶜ).ConnectedComponent ↦ C.supp.ncard)
      (split_order G S) hS (Or.inr hh') (t := t)
  · unfold Tough at ht
    push Not at ht
    obtain ⟨S, hS, hvol⟩ := ht
    let := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
    refine ⟨S, hS, ?_⟩
    simpa using potential_split hn (fun C : (G.induce Sᶜ).ConnectedComponent ↦ C.supp.ncard)
      (split_order G S) hS (Or.inl hvol.le) (t := t)

def corePotential (t n : ℕ) : ℝ := n + 2 * t

theorem split_core (h : ¬ Tough G t) : CanSplit G (corePotential t) := by
  unfold Tough at h
  push Not at h
  obtain ⟨S, hS, hvol⟩ := h
  let J := G.induce Sᶜ
  let := Fintype.ofFinite J.ConnectedComponent
  refine ⟨S, hS, ?_⟩
  have he : (Nat.card V : ℝ) = S.ncard + ∑ C : J.ConnectedComponent, (C.supp.ncard : ℝ) := by
    exact_mod_cast split_order G S
  have ht : 2 ≤ (Fintype.card J.ConnectedComponent : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hS
  have hs : (S.ncard : ℝ) ≤ t * (Fintype.card J.ConnectedComponent : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hvol.le
  have hh : corePotential t (Nat.card V) ≤ ∑ C : J.ConnectedComponent, corePotential t C.supp.ncard := by
    unfold corePotential
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith only [he, hs, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg t)]
  simpa [J] using hh

end

end Chvatal.Modules
