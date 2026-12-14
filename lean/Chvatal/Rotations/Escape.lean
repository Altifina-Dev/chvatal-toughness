import Chvatal.Rotations.Extend

/-! # The obstruction to assigning every end -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {S N V M : Type*} {A : System S N V M} {F : Finset (Finset V)} {k u : ℕ}
    {I : Finset N} {s : S} {L : Finset M} {root : N}

noncomputable def zone (F : Finset (Finset V)) (v : V) :=
  {U ∈ F | v ∈ U}.biUnion id

lemma zone_bound (h₁ : ∀ U ∈ F, U.card ≤ u)
    (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u^2) (v : V) :
    (zone F v).card ≤ u^3 := by
  let T := {U ∈ F | v ∈ U}
  calc
    _ ≤ ∑ U ∈ T, U.card := card_biUnion_le
    _ ≤ ∑ _U ∈ T, u := sum_le_sum fun U hU ↦ h₁ U (mem_filter.mp hU).1
    _ = T.card*u := by rw [sum_const,smul_eq_mul]
    _ ≤ u^2*u := Nat.mul_le_mul_right _ (h₂ v)
    _ = _ := (pow_succ _ _).symm

lemma in_zone {v y : V} {U : Finset V} (hu : U ∈ F) (hv : v ∈ U) (hy : y ∈ U) :
    y ∈ zone F v := mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,hv⟩,hy⟩

namespace System

noncomputable def watched (A : System S N V M) (s : S) (L : Finset M) (Q : Finset N) :=
  Q.image (A.pos s) ∪ L.image A.dst

lemma candidate_of_escape (h : A.Rigid F k I s L) {m : M} (hn : m ∉ L)
    (hu : A.usable s (insert m L)) (hi : A.src m ∈ A.sources F k I s L root)
    (he : A.dst m ∉ (A.watched s L (A.sources F k I s L root)).biUnion (zone F)) :
    A.Candidate F k I s L root s m := by
  have hh (n : M) (hn' : n ∈ L) (U : Finset V) (hU : U ∈ F) (hy : A.dst n ∈ U) :
      A.dst m ∉ U := fun h' ↦ he (mem_biUnion.mpr
        ⟨A.dst n,mem_union_right _ (mem_image_of_mem _ hn'),in_zone hU hy h'⟩)
  refine ⟨h.feasible,hu,?_,hn,hi,fun _ _ ↦ rfl,?_⟩
  · intro n hn₀ l hl₀ hne U hU hy hz
    rcases mem_insert.mp hn₀ with rfl|hn' <;> rcases mem_insert.mp hl₀ with rfl|hl
    · exact hne rfl
    · exact hh _ hl U hU hz hy
    · exact hh _ hn' U hU hy hz
    · exact h.separate _ hn' _ hl hne U hU hy hz
  · refine disjoint_left.mpr ?_
    intro i hb hi'
    obtain ⟨_,U,hU,hy,_,hx⟩ := mem_filter.mp hb
    exact he (mem_biUnion.mpr ⟨A.pos s i,
      mem_union_left _ (mem_image_of_mem _ (mem_insert_of_mem hi')),in_zone hU hx hy⟩)

structure Obstruction (A : System S N V M) (F : Finset (Finset V)) (k u : ℕ)
    (s : S) (L : Finset M) (Q : Finset N) (W : Finset V) : Prop where
  usable : A.usable s L
  many : 1 + k*L.card ≤ Q.card
  small : W.card ≤ u^3*(Q.card + L.card)
  confined : ∀ m ∉ L, A.usable s (insert m L) → A.src m ∈ Q → A.dst m ∈ W

theorem obstruction (hf : A.Feasible F k I s) (hk : 0 < k)
    (hm : ∀ t, ¬ A.Feasible F k (insert root I) t)
    (h₁ : ∀ U ∈ F, U.card ≤ u) (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u^2) :
    ∃ t L Q W, A.Obstruction F k u t L Q W := by
  obtain ⟨t,L,h,hmax⟩ := maximal hf hk hm
  let Q := A.sources F k I t L root
  let Y := A.watched t L Q
  refine ⟨t,L,Q,Y.biUnion (zone F),h.usable,?_,?_,?_⟩
  · have hn : root ∉ I := fun hi ↦ hm s (by rwa [insert_eq_of_mem hi])
    have hn' : root ∉ A.occupied F k I t L := fun hi ↦ hn (A.occupied_sub _ _ _ _ _ hi)
    unfold Q sources
    rw [card_insert_of_notMem hn']
    have := h.size
    omega
  · have hy : Y.card ≤ Q.card + L.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    calc
      _ ≤ ∑ v ∈ Y, (zone F v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ Y, u^3 := sum_le_sum fun v _ ↦ zone_bound h₁ h₂ v
      _ = u^3*Y.card := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  · intro m hn hu hi
    by_contra he
    exact hmax ⟨t,m,candidate_of_escape h hn hu hi he⟩

theorem assign [Fintype N] [Nonempty S] (A : System S N V M) (hk : 0 < k)
    (h₁ : ∀ U ∈ F, U.card ≤ u) (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u^2)
    (hescape : ∀ s L Q W, ¬ A.Obstruction F k u s L Q W) :
    ∃ s, A.Feasible F k univ s := by
  have grow (I : Finset N) : ∃ s, A.Feasible F k I s := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨s⟩ := ‹Nonempty S›
      exact ⟨s,fun _ _ ↦ by simp [occupants]⟩
    | @insert root I _ ih =>
      obtain ⟨s,hs⟩ := ih
      by_contra! h
      obtain ⟨t,L,Q,W,ht⟩ := obstruction hs hk h h₁ h₂
      exact hescape _ _ _ _ ht
  exact grow _

end System
end Chvatal.Rotations
