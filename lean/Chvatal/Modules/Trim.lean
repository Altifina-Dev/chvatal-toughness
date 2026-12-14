import Chvatal.Modules.Draw
import Chvatal.Modules.Slots

/-!
# Available neighbors after a second draw

Lists of possible children are pairwise disjoint and lie wholly
in the first set. The upper bound for the next draw reserves at
least half of each list. The old factor neighborhoods are also
tested, retaining a lower bound when the first set took at least
one two-thousandth.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {X B Y : Finset V} {m ℓ f k : ℕ} {p : ℝ}

def inclusion (X : Finset V) : ↥(↑X : Set V) ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype V] in
lemma restrict_image (X D : Finset V) :
    (restrictTo (inclusion X) D).image (inclusion X) = D ∩ X := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hy).2, y.property⟩
  · intro hx
    obtain ⟨hx, hx'⟩ := mem_inter.mp hx
    exact mem_image.mpr ⟨⟨x, hx'⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

omit [Fintype V] in
lemma impact_ambient {U : Finset ↥(↑X : Set V)} {D : Finset V}
    (h : Impact p (inclusion X) U D) :
    ((D ∩ U.image (inclusion X)).card : ℝ) ≤ 5 * p * D.card ∧
      ((D.card : ℝ) ≤ 2000 * (D ∩ X).card →
        p * (D ∩ X).card / 2 ≤ ((D ∩ U.image (inclusion X)).card : ℝ)) := by
  have he : (restrictTo (inclusion X) D ∩ U).image (inclusion X) =
      D ∩ U.image (inclusion X) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy, hy'⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2, mem_image_of_mem _ hy'⟩
    · intro hx
      obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨y, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩, rfl⟩
  rw [← he, ← restrict_image X D, card_image_of_injective _ (inclusion X).injective,
    card_image_of_injective _ (inclusion X).injective]
  exact h

def childLists (J : V → Finset V) (B : Finset V) := J '' (↑B : Set V)

omit [DecidableEq V] in
lemma child_bank {J : V → Finset V}
    (hd : (↑B : Set V).PairwiseDisjoint J) (hs : ∀ x ∈ B, (J x).card = m)
    (hl : ℓ ≤ m) (hf : m ≤ f) : Bank (childLists J B) ℓ f 1 := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hs x hx, and_iff_right hl]
  · intro x
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨⟨u, hu, rfl⟩, hx⟩ _ ⟨⟨v, hv, rfl⟩, hx'⟩
    have hh : u = v := by
      by_contra hn
      exact disjoint_left.mp (hd hu hv hn) hx hx'
    rw [hh]

omit [Fintype V] in
lemma trim {J : V → Finset V} {U : Finset ↥(↑X : Set V)}
    (hd : (↑B : Set V).PairwiseDisjoint J)
    (hs : ∀ x ∈ B, (J x).card = m ∧ J x ⊆ offers G X x)
    (hp : 5 * p ≤ 1 / 2) (hm : 2*k ≤ m)
    (hi : ∀ D ∈ childLists J B, Impact p (inclusion X) U D) :
    Children G B (X \ U.image (inclusion X)) k := by
  let R := U.image (inclusion X)
  have he (x : V) (hx : x ∈ B) : k ≤ (J x \ R).card := by
    have hh : ((J x ∩ R).card : ℝ) ≤ 5 * p * (J x).card :=
      (impact_ambient (hi _ ⟨x, hx, rfl⟩)).1
    have h' : 2 * ((J x ∩ R).card : ℝ) ≤ (J x).card := by
      linarith only [hh, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (J x).card)]
    have hb : 2 * (J x ∩ R).card ≤ (J x).card := by exact_mod_cast h'
    have hc := card_sdiff_add_card_inter (J x) R
    have hj := (hs x hx).1
    omega
  choose L hL hsize using fun x hx ↦ exists_subset_card_eq (he x hx)
  let A (x : V) := if hx : x ∈ B then L x hx else ∅
  have ha (x) (hx : x ∈ B) : A x ⊆ J x \ R ∧ (A x).card = k := by
    rw [show A x = L x hx by simp [A, hx]]
    exact ⟨hL x hx, hsize x hx⟩
  refine ⟨A, ?_, ?_⟩
  · intro x hx y hy hn
    exact (hd hx hy hn).mono ((ha x hx).1.trans sdiff_subset) ((ha y hy).1.trans sdiff_subset)
  · intro x hx
    refine ⟨(ha x hx).2, ?_⟩
    intro y hy
    obtain ⟨hy, hy'⟩ := mem_sdiff.mp ((ha x hx).1 hy)
    obtain ⟨hm, he⟩ := mem_filter.mp ((hs x hx).2 hy)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm, hy'⟩, he⟩

omit [DecidableEq V] in
lemma factor_card (hd : ∀ v, (F.neighborSet v).ncard = f) (x : V) :
    (offers F univ x).card = f := by
  rw [Join.offers_card, coe_univ, Set.inter_univ, hd]

lemma initial_degree (hd : ∀ v, (F.neighborSet v).ncard = f)
    (h : DegreeBounds (1 / 1000) f F X) :
    BalancedFirst (rows (offers F univ) f) X := by
  rintro _ ⟨x, _, rfl⟩
  have he : offers F univ x ∩ X = offers F X x := by ext; simp [offers, and_comm]
  rw [he, factor_card hd]
  have hh := h x
  constructor
  · have hh' : (f : ℝ) ≤ 2000 * (offers F X x).card := by linarith
    exact_mod_cast hh'
  · have hh' : 200 * ((offers F X x).card : ℝ) ≤ f := by linarith
    exact_mod_cast hh'

lemma initial_size (hf : 0 < f) (hd : ∀ v, (F.neighborSet v).ncard = f)
    (h : DegreeBounds (1 / 1000) f F X) :
    Fintype.card V ≤ 2000 * X.card ∧ 200 * X.card ≤ Fintype.card V :=
  factor_size (B := rows (offers F univ) f) hf hd (fun v ↦ ⟨v, (factor_card hd v).ge, rfl⟩) (initial_degree hd h)

lemma old_degree {U : Finset ↥(↑X : Set V)} (hp : 0 < p)
    (hd : ∀ v, (F.neighborSet v).ncard = f)
    (h : DegreeBounds (1 / 1000) f F X)
    (hi : ∀ D ∈ rows (offers F univ) f, Impact p (inclusion X) U D) :
    ∀ x, p * f / 4000 ≤ ((offers F (U.image (inclusion X)) x).card : ℝ) ∧
      ((offers F (U.image (inclusion X)) x).card : ℝ) ≤ 5 * p * f := by
  intro x
  have he (P : Finset V) : offers F univ x ∩ P = offers F P x := by ext; simp [offers, and_comm]
  have hh := impact_ambient (hi _ ⟨x, (factor_card hd x).ge, rfl⟩)
  rw [he, he, factor_card hd] at hh
  have h₀ : (f : ℝ) ≤ 2000 * (offers F X x).card := by linarith [(h x).1]
  refine ⟨?_, hh.1⟩
  linarith only [hh.2 h₀, mul_le_mul_of_nonneg_left h₀ hp.le]

end

end Chvatal.Modules
