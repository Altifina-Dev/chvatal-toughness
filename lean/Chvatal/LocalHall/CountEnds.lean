import Chvatal.LocalHall.Ends

/-!
# Counting the ordinary names after opening

Each new name in a test lies within distance one of a selected
vertex in the enlarged test. Count two possible names per affected
vertex and use the linear bound for balls.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Finset Covers Strands
open scoped Classical

variable {V N : Type*} [Fintype V] [DecidableEq V] [Fintype N]
    {G H P : SimpleGraph V} {d : V → ℕ} {S : Finset V}

def enlarge (G : SimpleGraph V) (X : Finset V) := X.biUnion (fun x => Covers.ball G x 1)

theorem enlarge_size (h : Linear G) (X : Finset V) :
    (enlarge G X).card ≤ 4 * X.card := by
  refine card_biUnion_le.trans ((sum_le_sum (fun x _ => ball_bound h x 1)).trans ?_)
  rw [sum_const, smul_eq_mul, mul_comm]

theorem affected (h : Linear G) (X : Finset V) (P : SimpleGraph V) :
    #{x ∈ X | (broken G P S).neighborSet x ≠ G.neighborSet x} ≤
      4 * (enlarge G X ∩ S).card := by
  refine (card_le_card ?_).trans (enlarge_size h (enlarge G X ∩ S))
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  have hh : ¬ G.neighborSet x ⊆ (broken G P S).neighborSet x :=
    fun h => hn (Set.Subset.antisymm (fun _ hw => broken_sub G P S hw) h)
  obtain ⟨y,hy,hne⟩ := Set.not_subset.mp hh
  have hit : ∃ z ∈ S, Near G 1 x z := by
    by_cases h₁ : x ∈ S
    · exact ⟨x,h₁,.refl _ _ _⟩
    · exact ⟨y,Classical.byContradiction fun h₂ => hne ⟨hy,.inr ⟨h₁,h₂⟩⟩,near_adj hy⟩
  obtain ⟨z,hz,hr⟩ := hit
  exact mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,Covers.mem_ball.mpr hr⟩,hz⟩,
    Covers.mem_ball.mpr hr.symm⟩

abbrev NewNames (H : SimpleGraph V) (d : V → ℕ) := Σ v, Fin (d v - (H.neighborSet v).ncard)

def position (H : SimpleGraph V) (d : V → ℕ) (n : NewNames H d) : V := n.1

omit [Fintype V] [DecidableEq V] in
theorem position_count (H : SimpleGraph V) (d : V → ℕ) (x : V) :
    {n | position H d n = x}.ncard = d x - (H.neighborSet x).ncard := by
  let e (i : Fin (d x - (H.neighborSet x).ncard)) : NewNames H d := ⟨x,i⟩
  have hi : Function.Injective e := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have he : {n | position H d n = x} = Set.range e := by
    ext n
    constructor
    · rintro (hn : n.1 = x)
      rcases n with ⟨v,i⟩
      change v = x at hn
      subst v
      exact ⟨i,rfl⟩
    · rintro ⟨_,rfl⟩
      rfl
  rw [he,Set.ncard_range_of_injective hi,Nat.card_fin]

omit [DecidableEq V] in
theorem positioned (h : H ≤ G) (hp : P ≤ H) (ha : H.IsAcyclic)
    (hd : ∀ v, (H.neighborSet v).ncard ≤ d v) :
    Cover G P d (position H d) H := by
  refine ⟨h,hp,ha,?_⟩
  intro x
  have hh := position_count H d x
  have he : {n | position H d n = x} =
      (↑(univ.filter fun n => x = position H d n) : Set (NewNames H d)) := by
    ext n
    simp [eq_comm]
  rw [he, Set.ncard_coe_finset] at hh
  simp only [hit, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hh,Nat.add_sub_of_le (hd x)]

omit [Fintype V] in
theorem count_in (n : N → V) (X : Finset V) :
    {i | n i ∈ X}.ncard = ∑ x ∈ X, {i | n i = x}.ncard := by
  have he (f : N → Prop) [DecidablePred f] :
      {i | f i}.ncard = (univ.filter f).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  simp_rw [he]
  exact (sum_card_fiberwise_eq_card_filter _ _ _).symm

theorem count_broken (n : N → V) (h : Linear G)
    (hd : ∀ v, d v ≤ 2) (hc : ∀ v, (G.neighborSet v).ncard + {i | n i = v}.ncard = d v)
    (X : Finset V) (P : SimpleGraph V) :
    {j | position (broken G P S) d j ∈ X}.ncard ≤
      #{i | n i ∈ X} + 8 * (enlarge G X ∩ S).card := by
  let W := broken G P S
  let bad (x) := W.neighborSet x ≠ G.neighborSet x
  have ha (x) :
      {j | position W d j = x}.ncard ≤ {i | n i = x}.ncard + if bad x then 2 else 0 := by
    rw [position_count]
    split
    · have := hd x
      omega
    · next hn =>
      have he := not_not.mp hn
      rw [he]
      have := hc x
      omega
  have ht := sum_le_sum (s := X) (fun x _ => ha x)
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← count_in, ← count_in] at ht
  have hh : {i | n i ∈ X}.ncard = #{i | n i ∈ X} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [hh] at ht
  refine ht.trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_right _ (affected (S := S) h X P)).trans_eq (by ring)

end Chvatal.LocalHall
