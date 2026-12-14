import Chvatal.LocalHall.AssembleBranches
import Chvatal.Thinning.Scale

/-!
# Access to the reserved centers

The arcs lead to centers. Adding the two sides at each center to the
metric lets us count positions reached by the two-step moves. For the
local Hall inequality one only needs the density of the listed arcs.
-/

noncomputable section

namespace Chvatal.LocalHall.Triples

open Cells Finset SimpleGraph Thinning Filter
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {B C : Set V} {β : ℝ} {f t M : ℕ}
    (T : Triples F B C β f)

def sameTriple (x y : V) :=
  ∃ i : ↥T.centers × Fin 2, (i.1.val = x ∧ (T.side i).val = y) ∨ (i.1.val = y ∧ (T.side i).val = x)

variable [Fintype V]

def extra (x : V) := univ.filter (T.sameTriple x)

theorem extra_card (x : V) : (T.extra x).card ≤ 2 := by
  by_cases hx : x ∈ T.centers
  · let c : T.centers := ⟨x,hx⟩
    let j (b : Fin 2) := (T.side (c,b)).val
    have hh : T.extra x ⊆ univ.image j := by
      intro y hy
      obtain ⟨i, h | h⟩ := (mem_filter.mp hy).2
      · have he : i.1 = c := Subtype.ext h.1
        exact mem_image.mpr ⟨i.2, mem_univ _, by unfold j; rw [← he]; exact h.2⟩
      · exact (Set.disjoint_left.mp T.apart (T.subset hx) (h.2 ▸ (T.side i).property)).elim
    exact (card_le_card hh).trans (card_image_le.trans (by simp))
  · have hh : T.extra x ⊆ {T.ban x} := by
      intro y hy
      obtain ⟨i, h | h⟩ := (mem_filter.mp hy).2
      · exact (hx (h.1 ▸ i.1.property)).elim
      · rw [mem_singleton, ← h.2, T.ban_side]
        exact h.1.symm
    exact (card_le_card hh).trans (by simp)

def add (K : Access V) : Access V where
  step x := K.step x ∪ T.extra x
  refl x := mem_union_left _ (K.refl x)
  symm x y h := by
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (K.symm _ _ h)
    obtain ⟨i, hi⟩ := (mem_filter.mp h).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi.symm⟩)

theorem add_triple (K : Access V) (i) :
    (T.side i).val ∈ (T.add K).step i.1.val :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, Or.inl ⟨rfl, rfl⟩⟩)

structure Network (t M : ℕ) where
  step : Access V
  target : Trial V Unit t → V
  centered : ∀ i, target i ∈ T.centers
  adjacent : ∀ i, F.Adj i.1 (target i)
  degree : ∀ v, ((step.step v).card : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) + 1
  arcs : ∀ i, target i ∈ step.step i.1
  triple : ∀ i, (T.side i).val ∈ step.step i.1.val
  sparse : Density Prod.fst target M ((t : ℝ) ^ (0.001 : ℝ))

theorem build (ht : PivotScale t) (hb : 2 ≤ (t : ℝ) ^ (0.000999 : ℝ))
    {u : Trial V Unit t → V}
    (hu : Selected F (fun _ : Unit => T.centers) t M u
      ((t : ℝ) ^ (1.000001 : ℝ) - 1) ((t : ℝ) ^ (0.00001 : ℝ))) :
    Nonempty (T.Network t M) := by
  let K := Access.ofArcs Prod.fst u
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by have := ht.large; omega)
  refine ⟨T.add K, u, fun i => (hu.1 i).1, fun i => (hu.1 i).2, ?_,
    fun i => mem_union_left _ (Access.arc_step Prod.fst u i), T.add_triple K, ?_⟩
  · intro v
    have hdeg := Access.ofArcs_degree Prod.fst u hu.2.1 v
    change ((K.step v ∪ T.extra v).card : ℝ) ≤ _
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hdeg (Nat.cast_le.mpr (T.extra_card v))).trans ?_
    have hg : 2 ≤ (t : ℝ) ^ (1.000001 : ℝ) := ht.base.trans
      (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num))
    have hh : 2 * (t : ℝ) ^ (1.000001 : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) := by
      have hb' := mul_le_mul_of_nonneg_right hb
        (Real.rpow_nonneg (Nat.cast_nonneg t) (1.000001 : ℝ))
      rw [← Real.rpow_add (zero_lt_one.trans_le ht'),
        show (0.000999 : ℝ) + 1.000001 = 1.001 by norm_num] at hb'
      exact hb'
    push_cast
    linarith
  · intro X hX
    have he := hu.2.2 X hX
    rw [← Set.ncard_coe_finset] at he
    simp only [coe_filter, mem_univ, true_and] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)) (Nat.cast_nonneg _))

theorem network (hb : 0 < β) :
    ∀ᶠ t : ℕ in atTop, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ ≤ γ₀ →
    ∀ {V : Type*} [Fintype V] {F : SimpleGraph V} {B C : Set V} {f M : ℕ}
      (T : Triples F B C β f), 0 < f → (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ X : Finset V, X.card ≤ M → ((F.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) →
      Nonempty (T.Network t M) := by
  obtain ⟨n, hn⟩ := thin (show 0 < β * (β/100) / 2 by positivity)
  filter_upwards [eventually_ge_atTop n, pivot_scale,
    eventually_power (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) < 0.000999 by norm_num)]
    with t ht hs he
  obtain ⟨γ₀, hg, hh⟩ := hn t ht
  refine ⟨γ₀, hg, ?_⟩
  intro γ hγ V _ F B C f M T hf hd hsp
  obtain ⟨u, hu⟩ := hh γ hγ F (fun _ : Unit => T.centers) f M (by simp) hf hd
    (fun v _ => by rw [div_mul_eq_mul_div]; exact (T.count v).1) hsp
  exact T.build hs he hu

end Chvatal.LocalHall.Triples
