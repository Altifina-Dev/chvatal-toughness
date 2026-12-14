import Chvatal.Layers
import Chvatal.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Basic.Finite.Sigma

/-!
# Assigning edges leaving sets by Hall's theorem

Each demand is an individual slot at a group. A path uses one of P
copies of an inside vertex, the unique local copy of an outside vertex
and finally one of K shared copies of that vertex. The common vertex
set W in the cut bound records the last transition.
-/

namespace Chvatal.Outside

open SimpleGraph

variable {I V : Type*} {G : SimpleGraph V} {U : I → Set V} {l : I → ℕ} {P K : ℕ}

abbrev Slot (l : I → ℕ) := Σ i : I, Fin (l i)
abbrev Inner (I V : Type*) (P : ℕ) := I × V × Fin P

def first (U : I → Set V) (l : I → ℕ) (P : ℕ) (a : Slot l) (b : Inner I V P) :=
  b.1 = a.1 ∧ b.2.1 ∈ U a.1

def edge (G : SimpleGraph V) (U : I → Set V) (P : ℕ) (b : Inner I V P) (c : I × V) :=
  c.1 = b.1 ∧ c.2 ∉ U b.1 ∧ G.Adj b.2.1 c.2

def last (I V : Type*) (K : ℕ) (c : I × V) (d : V × Fin K) := d.1 = c.2

def Covers (G : SimpleGraph V) (U : I → Set V) (W : Set V)
    (X Y : I → Set V) (i : I) : Prop :=
  ∀ x ∈ U i, ∀ y ∉ U i, G.Adj x y → x ∈ X i ∨ y ∈ Y i ∨ y ∈ W

def Bound (G : SimpleGraph V) (U : I → Set V) (l : I → ℕ) (P K : ℕ) : Prop :=
  ∀ (T : Finset I) (W : Set V) (X Y : I → Set V), (∀ i ∈ T, Covers G U W X Y i) →
    ∑ i ∈ T, l i ≤ ∑ i ∈ T, (P * (X i).ncard + (Y i).ncard) + K * W.ncard

variable [Finite I] [Finite V]

/-- Count a disjoint collection by the first coordinate in a product. -/
theorem sum_fibers {E : Type*} [Finite E] (T : Finset I) (X : I → Set E)
    {Z : Set (I × E)} (h : ∀ i ∈ T, ∀ x ∈ X i, (i,x) ∈ Z) :
    ∑ i ∈ T, (X i).ncard ≤ Z.ncard := by
  classical
  induction T using Finset.induction_on generalizing Z with
  | empty => simp
  | @insert i T hi ih =>
    let R : Set (I × E) := Prod.mk i '' X i
    have hr : R ⊆ Z := by
      rintro _ ⟨x,hx,rfl⟩
      exact h i (Finset.mem_insert_self _ _) x hx
    have hs : ∀ j ∈ T, ∀ x ∈ X j, (j,x) ∈ Z \ R := by
      intro j hj x hx
      refine ⟨h j (Finset.mem_insert_of_mem hj) x hx, ?_⟩
      rintro ⟨y,_,he⟩
      exact hi ((show j = i from (congrArg Prod.fst he).symm) ▸ hj)
    have hc : R.ncard = (X i).ncard := Set.ncard_image_of_injective _ fun _ _ e ↦ congrArg Prod.snd e
    rw [Finset.sum_insert hi, ← hc]
    apply (Nat.add_le_add_left (ih hs) _).trans
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_right, Set.union_sdiff_cancel hr]

lemma slot_bound (A : Set (Slot l)) (T : Finset I) (h : ∀ a ∈ A, a.fst ∈ T) :
    A.ncard ≤ ∑ i ∈ T, l i := by
  let F (i : I) : Set (Slot l) := Sigma.mk i '' (Set.univ : Set (Fin (l i)))
  have hs : A ⊆ ⋃ i ∈ T, F i := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨a.fst, Set.mem_iUnion.mpr ⟨h a ha, a.snd, trivial, rfl⟩⟩
  apply (Set.ncard_le_ncard hs).trans
  apply (Finset.set_ncard_biUnion_le T F).trans
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ, Nat.card_fin])

lemma to_cut (h : Bound G U l P K) :
    Layers.Cut (first U l P) (edge G U P) (last I V K) := by
  classical
  intro A B C
  let T := (Sigma.fst '' A).toFinite.toFinset
  let W := Prod.snd '' C
  let X (i : I) := {x ∈ U i | ∀ k : Fin P, (i,x,k) ∉ B}
  let Y (i : I) := {y | (i,y) ∈ nextSet (edge G U P) B \ C}
  have ha := slot_bound A T (fun a ha ↦ by
    simp only [T, Set.Finite.mem_toFinset]
    exact ⟨a,ha,rfl⟩)
  have hc : ∀ i ∈ T, Covers G U W X Y i := by
    intro i _ x hx y hy e
    by_cases hxb : ∀ k : Fin P, (i,x,k) ∉ B
    · exact .inl ⟨hx,hxb⟩
    push Not at hxb
    obtain ⟨k,hk⟩ := hxb
    by_cases hcy : (i,y) ∈ C
    · exact .inr (.inr ⟨(i,y),hcy,rfl⟩)
    exact .inr (.inl ⟨⟨(i,x,k),hk,rfl,hy,e⟩,hcy⟩)
  have hb := ha.trans (h T W X Y hc)
  rw [Finset.sum_add_distrib] at hb
  apply hb.trans
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · let Q (i : I) := X i ×ˢ (Set.univ : Set (Fin P))
    have hq : ∀ i ∈ T, ∀ b ∈ Q i, (i,b) ∈ nextSet (first U l P) A \ B := by
      intro i hi b hbi
      simp only [T, Set.Finite.mem_toFinset] at hi
      obtain ⟨a, hm, rfl⟩ := hi
      exact ⟨⟨a,hm,rfl,hbi.1.1⟩,hbi.1.2 b.2⟩
    apply le_trans _ (sum_fibers T Q hq)
    exact Finset.sum_le_sum fun i _ ↦ by
      unfold Q
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin, Nat.mul_comm]
  · exact sum_fibers T Y (fun _ _ _ hy ↦ hy)
  · have hs : W ×ˢ (Set.univ : Set (Fin K)) ⊆ nextSet (last I V K) C := by
      rintro ⟨y,k⟩ ⟨⟨c,hc,rfl⟩,_⟩
      exact ⟨c,hc,rfl⟩
    apply le_trans _ (Set.ncard_le_ncard hs)
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin, Nat.mul_comm]

/-- The assigned edges are indexed by local slots. Distinct slots in the
same group have distinct outside ends. -/
structure Selection (G : SimpleGraph V) (U : I → Set V) (l : I → ℕ) (P K : ℕ) where
  inside : Slot l → V
  outside : Slot l → V
  mem : ∀ a, inside a ∈ U a.fst
  out : ∀ a, outside a ∉ U a.fst
  adj : ∀ a, G.Adj (inside a) (outside a)
  distinct : ∀ i, Function.Injective (fun j : Fin (l i) ↦ outside ⟨i,j⟩)
  capacity : ∀ i x, {j : Fin (l i) | inside ⟨i,j⟩ = x}.ncard ≤ P
  total : ∀ y, {a : Slot l | outside a = y}.ncard ≤ K

theorem choose_edges (h : Bound G U l P K) : Nonempty (Selection G U l P K) := by
  obtain ⟨b,c,d,hb,hc,hd,he⟩ := Layers.paths (to_cut h)
  have he1 (a : Slot l) : (b a).1 = a.1 := (he a).1.1
  have he2 (a : Slot l) : (c a).1 = a.1 := (he a).2.1.1.trans (he1 a)
  have he3 (a : Slot l) : (d a).1 = (c a).2 := (he a).2.2
  refine ⟨⟨fun a ↦ (b a).2.1, fun a ↦ (c a).2, fun a ↦ (he a).1.2,
    fun a ↦ he1 a ▸ (he a).2.1.2.1, fun a ↦ (he a).2.1.2.2, ?_, ?_, ?_⟩⟩
  · intro i j k h
    have e : (⟨i,j⟩ : Slot l) = ⟨i,k⟩ :=
      hc (Prod.ext ((he2 _).trans (he2 ⟨i,k⟩).symm) h)
    simpa using e
  · intro i x
    have hh : Set.InjOn (fun j : Fin (l i) ↦ (b ⟨i,j⟩).2.2)
        {j : Fin (l i) | (b ⟨i,j⟩).2.1 = x} := by
      intro j hj k hk heq
      have e : (⟨i,j⟩ : Slot l) = ⟨i,k⟩ :=
        hb (Prod.ext ((he1 _).trans (he1 ⟨i,k⟩).symm)
          (Prod.ext (Eq.trans hj (Eq.symm hk)) heq))
      simpa using e
    rw [← hh.ncard_image]
    exact Set.ncard_le_card _ |>.trans (Nat.card_fin P).le
  · intro y
    have hh : Set.InjOn (fun a ↦ (d a).2) {a | (c a).2 = y} := by
      intro a ha a' ha' e
      exact hd (Prod.ext (((he3 a).trans ha).trans ((he3 a').trans ha').symm) e)
    rw [← hh.ncard_image]
    exact Set.ncard_le_card _ |>.trans (Nat.card_fin K).le

end Chvatal.Outside
