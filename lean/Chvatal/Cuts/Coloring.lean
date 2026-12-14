import Chvatal.Toughness
import Chvatal.TutteCut
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting connected groups without coding a tree exploration

Color every vertex using q colors, with zero meaning deleted. For a fixed
connected U of order at most q/2, at least half the colorings avoid zero
on U. Recolor its external neighbors zero and remember their old colors.
Then U is exactly the component of its specified vertex among the nonzero
vertices. Thus a coloring can serve only one group through that vertex.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {q : ℕ} [NeZero q]

abbrev Coloring (V : Type*) (q : ℕ) := V → Fin q

def blocked (U : Set V) (q : ℕ) [NeZero q] : Set (Coloring V q) :=
  {ω | ∃ x ∈ U, ω x = 0}

def isolated (G : SimpleGraph V) (U : Set V) (q : ℕ) [NeZero q] :
    Set (Coloring V q) :=
  {ω | (∀ x ∈ U, ω x ≠ 0) ∧ (∀ x ∈ neighbors G U \ U, ω x = 0)}

private lemma fixed_color (x : V) :
    {ω : Coloring V q | ω x = 0}.ncard * q ≤ Nat.card (Coloring V q) := by
  let Z := {ω : Coloring V q | ω x = 0}
  let f : Z × Fin q → Coloring V q := fun p ↦ Function.update p.1.val x p.2
  have hf : Function.Injective f := by
    rintro ⟨ω,i⟩ ⟨τ,j⟩ e
    refine Prod.ext (Subtype.ext (funext fun y ↦ ?_)) ?_
    · change ω.val y = τ.val y
      by_cases h : y = x
      · subst y
        exact Eq.trans ω.property (Eq.symm τ.property)
      · simpa [f,h] using congrFun e y
    · simpa [f] using congrFun e x
  have he := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin] at he
  exact he

theorem avoid_color {U : Set V} (hu : 2 * U.ncard ≤ q) :
    Nat.card (Coloring V q) ≤ 2 * (blocked U q)ᶜ.ncard := by
  let N := Nat.card (Coloring V q)
  let A (x : V) := {ω : Coloring V q | ω x = 0}
  have hs : blocked U q ⊆ ⋃ x ∈ U.toFinite.toFinset, A x := by
    rintro ω ⟨x,hx,e⟩
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨by simpa using hx,e⟩⟩
  have hh : (blocked U q).ncard * q ≤ U.ncard * N := by
    apply (Nat.mul_le_mul_right q ((Set.ncard_le_ncard hs).trans
      (set_ncard_biUnion_le _ _))).trans
    rw [sum_mul]
    have he := sum_le_card_nsmul U.toFinite.toFinset (fun x ↦ (A x).ncard * q) N
      (fun x _ ↦ fixed_color x)
    rwa [smul_eq_mul, ← Set.ncard_eq_toFinset_card] at he
  have he : 2 * (blocked U q).ncard ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos q)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (by
      rw [← mul_assoc, mul_comm N]
      exact Nat.mul_le_mul_right _ hu)
  have := (blocked U q).ncard_add_ncard_compl
  unfold N at he
  omega

theorem many_isolated {U : Set V} {a : ℕ} (hu : 2 * U.ncard ≤ q)
    (ha : (neighbors G U \ U).ncard ≤ a) :
    Nat.card (Coloring V q) ≤ (isolated G U q).ncard * (2 * q^a) := by
  let X := neighbors G U \ U
  let Y := (blocked U q)ᶜ
  let paint (ω : Y) (x : V) := if x ∈ X then 0 else ω.val x
  have hp (ω : Y) : paint ω ∈ isolated G U q := by
    constructor
    · intro x hx h
      have hn : x ∉ X := fun e ↦ e.2 hx
      exact ω.property ⟨x,hx,by simpa [paint,hn] using h⟩
    · intro x hx
      exact ite_eq_left (show x ∈ X from hx)
  let f : Y → ↥(isolated G U q) × (X → Fin q) := fun ω ↦
    (⟨paint ω,hp ω⟩,fun x ↦ ω.val x.val)
  have hi : Function.Injective f := by
    intro ω τ e
    apply Subtype.ext
    funext x
    by_cases h : x ∈ X
    · exact congrFun (Prod.mk.inj e).2 ⟨x,h⟩
    · have h' : paint ω = paint τ := congrArg Subtype.val (Prod.mk.inj e).1
      simpa [paint,h] using congrFun h' x
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hh
  apply (avoid_color hu).trans
  rw [mul_left_comm _ 2]
  exact Nat.mul_le_mul_left _ (hh.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos q) ha)))

omit [Finite V] in
lemma isolated_subset {U W : Set V} {ω : Coloring V q} {v : V}
    (hu : (G.induce U).Connected) (hv : v ∈ U) (hw : v ∈ W)
    (h : ω ∈ isolated G U q) (e : ω ∈ isolated G W q) : U ⊆ W := by
  intro u hx
  let L : Set U := Subtype.val ⁻¹' W
  have hh : ∀ a ∈ L, ∀ b, (G.induce U).Adj a b → b ∈ L := by
    intro a ha b hab
    by_contra hb
    exact h.1 b.val b.property (e.2 b.val ⟨⟨a.val,ha,hab⟩,hb⟩)
  exact mem_of_closed hh hw (hu ⟨v,hv⟩ ⟨u,hx⟩)

theorem initial_bound (F : Finset (Set V)) (v : V) {a : ℕ}
    (hh : ∀ U ∈ F, v ∈ U ∧ (G.induce U).Connected ∧
      2 * U.ncard ≤ q ∧ (neighbors G U \ U).ncard ≤ a) :
    F.card ≤ 2 * q^a := by
  let E (U : Set V) := isolated G U q
  have hd : (F : Set (Set V)).PairwiseDisjoint E := by
    intro U hU W hW hn
    obtain ⟨hu,hu',_⟩ := hh _ hU
    obtain ⟨hw,hw',_⟩ := hh _ hW
    refine Set.disjoint_left.mpr fun ω h e ↦ ?_
    exact hn (Set.Subset.antisymm (isolated_subset hu' hu hw h e)
      (isolated_subset hw' hw hu e h))
  have he : ∑ U ∈ F, (E U).ncard ≤ Nat.card (Coloring V q) := by
    have := F.finite_toSet.ncard_biUnion (fun U _ ↦ (E U).toFinite) hd
    rw [finsum_mem_eq_finite_toFinset_sum _ F.finite_toSet] at this
    simpa using this.symm.le.trans (Set.ncard_le_card _)
  have hx (U : Set V) (hu : U ∈ F) :
      Nat.card (Coloring V q) ≤ (E U).ncard * (2 * q^a) :=
    many_isolated (hh U hu).2.2.1 (hh U hu).2.2.2
  have hc := card_nsmul_le_sum _ _ _ hx
  rw [smul_eq_mul, ← sum_mul] at hc
  have hp : 0 < Nat.card (Coloring V q) := Nat.card_pos
  exact Nat.le_of_mul_le_mul_right ((hc.trans (Nat.mul_le_mul_right _ he)).trans_eq
    (mul_comm _ _)) hp

end Chvatal.Cuts
