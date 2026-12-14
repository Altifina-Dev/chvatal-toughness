import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Chvatal.Cuts.Cover

/-!
# Tests for strong groups

Each target partition is a map on the initial pieces. Every test gives
j ordered pairs of pieces. In the application these come from a matching
of marks. We need only the pairs, since the decision to merge two parts
depends solely on them.
-/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {A E : Type*} {j : ℕ}

def Refines (s p : A → A) : Prop := ∀ x y, s x = s y → p x = p y

noncomputable def collapse (s : A → A) (x y z : A) :=
  if s z = s x then s y else s z

theorem collapse_refines {s p : A → A} (h : Refines s p) {x y : A} (he : p x = p y) :
    Refines (collapse s x y) p := by
  intro u v e
  unfold collapse at e
  split at e <;> split at e <;> grind [Refines]

variable [Fintype A]

noncomputable def parts (s : A → A) := (univ.image s).card

theorem parts_drop {s : A → A} {x y : A} (h : s x ≠ s y) :
    parts (collapse s x y) < parts s := by
  unfold parts
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    unfold collapse
    split
    · exact mem_image.mpr ⟨y,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨z,mem_univ _,rfl⟩
  · intro hn
    obtain ⟨z,_,he⟩ := mem_image.mp (hn (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
    unfold collapse at he
    split at he
    · exact h he.symm
    · contradiction

variable (pair : E → Fin j → A × A)

def same (p : A → A) (e : E) (i : Fin j) :=
  p (pair e i).1 = p (pair e i).2

def useful (ρ : ℝ) (e : E) (p : A → A) : Prop :=
  (#{i | same pair p e i} : ℝ) ≤ ρ * j

/-- If every refinement of a target admits a crossing test, a single
sequence of at most k tests suffices for a fraction ρ^k of any target
family still compatible with the starting partition. -/
theorem one_trial (U : Finset (A → A))
    (crossing : ∀ s p, p ∈ U → Refines s p → ∃ e, ∀ i, ¬ same pair s e i)
    (hj : 0 < j) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (k : ℕ)
    (s : A → A) (hs : parts s ≤ k) (Q : Finset (A → A)) (hq : Q ⊆ U)
    (h : ∀ p ∈ Q, Refines s p) :
    ∃ F : Finset E, F.card ≤ k ∧ ρ^k * Q.card ≤ ((hits (useful pair ρ) Q F).card : ℝ) := by
  induction k generalizing s Q with
  | zero =>
    by_cases hn : Q.Nonempty
    · obtain ⟨p,hp⟩ := hn
      obtain ⟨e,he⟩ := crossing s p (hq hp) (h p hp)
      let i : Fin j := ⟨0,hj⟩
      have := parts_drop (s := s) (x := (pair e i).1) (y := (pair e i).2) (he i)
      omega
    · exact ⟨∅,by simp, by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  | succ k ih =>
    by_cases hn : Q.Nonempty
    swap
    · exact ⟨∅,by simp, by simp [not_nonempty_iff_eq_empty.mp hn]⟩
    obtain ⟨p,hp⟩ := hn
    obtain ⟨e,he⟩ := crossing s p (hq hp) (h p hp)
    let B := {q ∈ Q | ¬ useful pair ρ e q}
    let G := {q ∈ Q | useful pair ρ e q}
    have hl (q : A → A) (hqb : q ∈ B) :
        ρ * j ≤ (#{i | same pair q e i} : ℝ) :=
      le_of_not_ge (mem_filter.mp hqb).2
    obtain ⟨i,hi⟩ := popular hj B (fun q i ↦ same pair q e i) hl
    let C := {q ∈ B | same pair q e i}
    let t := collapse s (pair e i).1 (pair e i).2
    have hc : C ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
    have ht : parts t ≤ k := Nat.le_of_lt_succ ((parts_drop (he i)).trans_le hs)
    have hh (q : A → A) (hu : q ∈ C) : Refines t q :=
      collapse_refines (h q (hc hu)) (mem_filter.mp hu).2
    obtain ⟨F,hF,hcov⟩ := ih t ht C (hc.trans hq) hh
    refine ⟨insert e F, (card_insert_le _ _).trans (by omega),?_⟩
    have hu : G ∪ hits (useful pair ρ) C F ⊆ hits (useful pair ρ) Q (insert e F) := by
      intro q hq'
      rcases mem_union.mp hq' with hg|hd
      · obtain ⟨hm,he'⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨hm,e,mem_insert_self _ _,he'⟩
      · obtain ⟨hm,d,hfd,hd'⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨hc hm,d,mem_insert_of_mem hfd,hd'⟩
    have hd : Disjoint G (hits (useful pair ρ) C F) := by
      apply disjoint_left.mpr
      intro q hg hd
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2 (mem_filter.mp hg).2
    have hm := card_le_card hu
    rw [card_union_of_disjoint hd] at hm
    have hsplit : G.card + B.card = Q.card := card_filter_add_card_filter_not _
    have heq : (Q.card : ℝ) = G.card + (B.card : ℝ) := by exact_mod_cast hsplit.symm
    rw [heq, mul_add]
    apply le_trans _ (Nat.cast_le.mpr hm)
    rw [Nat.cast_add]
    apply add_le_add
    · exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hρ hr)
    · rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans hcov

/-- Cover all admissible targets. The chosen exponent a may be any
upper bound on the number of initial pieces. -/
theorem tests (U : Finset (A → A))
    (crossing : ∀ s p, p ∈ U → Refines s p → ∃ e, ∀ i, ¬ same pair s e i)
    (hj : 0 < j) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1) {a k : ℕ}
    (ha : Fintype.card A ≤ a) (ha' : 0 < a)
    (hk : (ρ⁻¹)^a * (2 + a * Real.log a) ≤ k) :
    ∃ T : Finset E, T.card ≤ k * a ∧ ∀ p ∈ U, ∃ e ∈ T, useful pair ρ e p := by
  refine full_cover (ρ := ρ^a) _ _ ?_ (k := k) ?_
  · intro Q hQ
    have hs : parts (@id A) ≤ a := (card_image_le.trans (card_univ.le)).trans ha
    exact one_trial pair U crossing hj hρ.le hr a id hs Q hQ
      (fun p _ _ _ e ↦ congrArg p e)
  · have h1 : U.card ≤ a^a := by
      apply (card_le_univ _).trans
      rw [Fintype.card_fun]
      exact (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right ha' ha)
    have h2 : (2 + a * Real.log a) ≤ (k : ℝ) * ρ ^ a := by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hk
      rwa [mul_comm (k : ℝ)]
    have hp : (0 : ℝ) < a := by exact_mod_cast ha'
    have h3 : ((a^a : ℕ) : ℝ) = Real.exp (a * Real.log a) := by
      rw [Real.exp_nat_mul, Real.exp_log hp, Nat.cast_pow]
    exact (Nat.cast_le.mpr h1).trans_lt (h3.trans_lt (Real.exp_lt_exp.mpr (by linarith)))

end Chvatal.Cuts
