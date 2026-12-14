import Chvatal.Cuts.Trials
import Chvatal.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Matchings for strong groups

A small vertex cover is the only obstruction to extending a greedy
matching. Applying the trial lemma to these matchings gives one family
which works simultaneously for every admissible partition.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V A : Type*} {G : SimpleGraph V} {j : ℕ}

structure Test (G : SimpleGraph V) (j : ℕ) where
  ends : Fin j → Bool → V
  adj : ∀ i, G.Adj (ends i false) (ends i true)
  inj : Function.Injective (fun p : Fin j × Bool ↦ ends p.1 p.2)

namespace Test

def vertices (M : Test G j) :=
  Set.range (fun p : Fin j × Bool ↦ M.ends p.1 p.2)

theorem ncard (M : Test G j) : M.vertices.ncard = 2*j := by
  rw [vertices, Set.ncard_range_of_injective M.inj,
    Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.mul_comm]

def pair (label : V → A) (M : Test G j) (i : Fin j) :=
  (label (M.ends i false), label (M.ends i true))

noncomputable def retained (M : Test G j) (S : Set V) : Finset (Fin j) := by
  classical
  exact {i | M.ends i false ∈ S ∧ M.ends i true ∈ S}

theorem greedy (e : V → V → Prop)
    (h : ∀ X : Set V, X.ncard ≤ 2*j → ∃ x ∉ X, ∃ y ∉ X, G.Adj x y ∧ e x y) :
    ∃ M : Test G j, ∀ i, e (M.ends i false) (M.ends i true) := by
  induction j with
  | zero =>
    exact ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun p ↦ Fin.elim0 p.1⟩,
      fun i ↦ Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨M,he⟩ := ih (fun X hX ↦ h X (by omega))
    obtain ⟨x,hx,y,hy,ha,hr⟩ := h M.vertices (by rw [M.ncard]; omega)
    let f : Bool → V := fun b ↦ if b then y else x
    have hnew (b : Bool) : f b ∉ M.vertices := by cases b; exact hx; exact hy
    have hin : Function.Injective f := by
      intro b c h
      cases b <;> cases c <;> simp_all only [f, Bool.false_eq_true, ite_false, ite_true,
        ha.ne, ha.ne.symm]
    let g : Fin (j+1) → Bool → V := Fin.cons f M.ends
    have hg : Function.Injective (fun p : Fin (j+1) × Bool ↦ g p.1 p.2) := by
      rintro ⟨i,b⟩ ⟨k,c⟩ h
      change g i b = g k c at h
      cases i using Fin.cases <;> cases k using Fin.cases <;>
        simp only [g,Fin.cons_zero,Fin.cons_succ] at h
      · rw [hin h]
      · exact (hnew b ⟨(_,c),h.symm⟩).elim
      · exact (hnew c ⟨(_,b),h⟩).elim
      · rename_i i k
        have h' : (i,b) = (k,c) := M.inj h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
        rfl
    have hadj (i : Fin (j+1)) : G.Adj (g i false) (g i true) := by
      cases i using Fin.cases
      · exact ha
      · simpa only [g,Fin.cons_succ] using M.adj _
    refine ⟨⟨g,hadj,hg⟩,?_⟩
    intro i
    change e (g i false) (g i true)
    cases i using Fin.cases
    · exact hr
    · simpa only [g,Fin.cons_succ] using he _

end Test

variable [Fintype A]

def Strong (G : SimpleGraph V) (label : V → A) (U : Finset (A → A)) (j : ℕ) :=
  ∀ p ∈ U, ∀ X : Set V, X.ncard ≤ 2*j →
    ∃ x ∉ X, ∃ y ∉ X, G.Adj x y ∧ p (label x) ≠ p (label y)

theorem strong_tests {label : V → A} {U : Finset (A → A)}
    (hs : Strong G label U j) (hj : 0 < j) {θ : ℝ} (hθ : 0 < θ) (hr : θ ≤ 1) {a k : ℕ}
    (ha : Fintype.card A ≤ a) (ha' : 0 < a)
    (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k) :
    ∃ T : Finset (Test G j), T.card ≤ k * a ∧
      ∀ S : Set V, (∀ M ∈ T, θ * j ≤ ((M.retained S).card : ℝ)) →
        ∀ p ∈ U, ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ p (label x) ≠ p (label y) := by
  have hc : ∀ s p, p ∈ U → Refines s p →
      ∃ M : Test G j, ∀ i, ¬ same (Test.pair label) s M i := by
    intro s p hp href
    obtain ⟨M,hm⟩ := Test.greedy (fun x y ↦ p (label x) ≠ p (label y)) (hs p hp)
    exact ⟨M,fun i he ↦ hm i (href _ _ he)⟩
  rw [← inv_div] at hk
  obtain ⟨T,ht,hcov⟩ := tests _ U hc hj (by linarith : 0 < θ/2) (by linarith) ha ha' hk
  refine ⟨T,ht,?_⟩
  intro S hS p hp
  obtain ⟨M,hm,hu⟩ := hcov p hp
  by_contra! h
  have hi : M.retained S ⊆ {i ∈ (univ : Finset (Fin j)) | same (Test.pair label) p M i} := by
    intro i he
    obtain ⟨_,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, h _ hx _ hy (M.adj i)⟩
  have hh := (hS M hm).trans ((Nat.cast_le.mpr (card_le_card hi)).trans hu)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  nlinarith [mul_pos hθ hj']

end Chvatal.Cuts
