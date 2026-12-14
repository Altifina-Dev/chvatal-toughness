import Chvatal.Modules.Bank

/-!
# Restricting the ordinary lists to a new sample space

The pullback keeps the original length. Besides the original
lists, include a disjoint family of short lists and the new
factor neighborhoods. Only the short lists can contribute
below the original minimum length.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [DecidableEq V] [DecidableEq W] [Fintype W]
    {B C : Set (Finset V)} {b ℓ a f : ℕ} {F : SimpleGraph W}

def restrictTo (e : W ↪ V) (D : Finset V) := univ.filter (fun x ↦ e x ∈ D)

omit [DecidableEq W] in
lemma restrict_size (e : W ↪ V) (D : Finset V) : (restrictTo e D).card ≤ D.card := by
  apply card_le_card_of_injOn e
  · exact fun _ hx ↦ (mem_filter.mp hx).2
  · exact e.injective.injOn

def old (B : Set (Finset V)) (e : W ↪ V) (i : ↥B) := restrictTo e i.val

abbrev Test (B C : Set (Finset V)) (W : Type u) := (↥B ⊕ ↥C) ⊕ W

def rowsAt (B C : Set (Finset V)) (F : SimpleGraph W) (e : W ↪ V) : Test B C W → Finset W :=
  Sum.elim (Sum.elim (old B e) (old C e)) (offers F univ)

def lengths (B C : Set (Finset V)) (W : Type u) (f : ℕ) : Test B C W → ℕ :=
  Sum.elim (Sum.elim (sizes B) (sizes C)) (fun _ ↦ f)

variable [Fintype V]

lemma old_incidence (h : Bank B b f a) (e : W ↪ V) (x : W) :
    (testsAt (old B e) x).card ≤ a := by
  have hh : Subtype.val '' (↑(testsAt (old B e) x) : Set ↥B) ⊆
      {D | D ∈ B ∧ e x ∈ D} := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.property, (mem_filter.mp (mem_filter.mp hi).2).2⟩
  have hc := Set.ncard_le_ncard hh
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hc
  exact hc.trans (h.count _)

lemma factor_at (h : ∀ x, (F.neighborSet x).ncard = f) (x : W) :
    (testsAt (offers F univ) x).card ≤ f := by
  have he : testsAt (offers F univ) x ⊆ offers F univ x := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hy).2).2.symm⟩
  apply (card_le_card he).trans
  rw [Join.offers_card, coe_univ, Set.inter_univ, h]

lemma restricted (hb : Bank B b f a) (hc : Bank C ℓ f 1)
    (hℓ : 1 ≤ ℓ) (hl : ℓ ≤ b) (hbf : b ≤ f) (ha : a + 1 + f ≤ b^4)
    (hdeg : ∀ x, (F.neighborSet x).ncard = f) (e : W ↪ V) :
    Ordinary ℓ (rowsAt B C F e) (lengths B C W f) := by
  constructor
  · rintro ((i | j) | x)
    · exact restrict_size e i.val
    · exact restrict_size e j.val
    · change (offers F univ x).card ≤ f
      rw [Join.offers_card, coe_univ, Set.inter_univ, hdeg]
  · rintro ((i | j) | _)
    · exact hl.trans (hb.size _ i.property).1
    · exact (hc.size _ j.property).1
    · exact hl.trans hbf
  intro x r
  let T := tests (rowsAt B C F e) (lengths B C W f) x r
  let D := (testsAt (old B e) x).image (fun i ↦ (Sum.inl (.inl i) : Test B C W))
  let E := (testsAt (old C e) x).image (fun i ↦ (Sum.inl (.inr i) : Test B C W))
  let N := (testsAt (offers F univ) x).image (fun i ↦ (Sum.inr i : Test B C W))
  have hd : D.card ≤ a := card_image_le.trans (old_incidence hb e x)
  have he : E.card ≤ 1 := card_image_le.trans (old_incidence hc e x)
  have hn : N.card ≤ f := card_image_le.trans (factor_at hdeg x)
  have hs : ∀ i ∈ T, (i ∈ D ∨ i ∈ N) ∧ b ≤ r ∨ i ∈ E ∧ ℓ ≤ r := by
    rintro ((i | j) | y) hi
    · obtain ⟨h, hr⟩ := mem_filter.mp hi
      have hh : i ∈ testsAt (old B e) x := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
      exact Or.inl ⟨Or.inl (mem_image_of_mem _ hh), (hb.size _ i.property).1.trans_eq hr⟩
    · obtain ⟨h, hr⟩ := mem_filter.mp hi
      have hh : j ∈ testsAt (old C e) x := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
      exact Or.inr ⟨mem_image_of_mem _ hh, (hc.size _ j.property).1.trans_eq hr⟩
    · obtain ⟨h, hr⟩ := mem_filter.mp hi
      have hh : y ∈ testsAt (offers F univ) x := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
      exact Or.inl ⟨Or.inr (mem_image_of_mem _ hh), hbf.trans_eq hr⟩
  by_cases hr : b ≤ r
  · have hh : T ⊆ D ∪ N ∪ E := by
      intro i hi
      exact mem_union.mpr ((hs i hi).imp (fun h ↦ mem_union.mpr h.1) And.left)
    refine (card_le_card hh).trans ((card_union_le _ _).trans ?_)
    have hd' := card_union_le D N
    exact le_trans (by omega : (D ∪ N).card + E.card ≤ b^4) (Nat.pow_le_pow_left hr _)
  · have hh (i) (hi : i ∈ T) := (hs i hi).resolve_left (fun h ↦ hr h.2)
    by_cases hz : T.Nonempty
    · obtain ⟨i, hi⟩ := hz
      have hh' : T ⊆ E := fun i hi ↦ (hh i hi).1
      exact (card_le_card hh').trans (he.trans (Nat.one_le_pow _ _ (hℓ.trans (hh _ hi).2)))
    · change T.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hz]
      exact Nat.zero_le _

omit [DecidableEq V] [DecidableEq W] [Fintype W] [Fintype V] in
lemma length_bound (hb : Bank B b f a) (hc : Bank C ℓ f 1)
    (i : Test B C W) : lengths B C W f i ≤ f := by
  rcases i with ((i | j) | _)
  · exact (hb.size _ i.property).2
  · exact (hc.size _ j.property).2
  · exact le_refl _

omit [DecidableEq W] [Fintype V] in
lemma has_factor (B C : Set (Finset V)) (F : SimpleGraph W) (f : ℕ) (e : W ↪ V) :
    FactorLists F f (rowsAt B C F e) (lengths B C W f) := by
  intro x
  refine ⟨.inr x, ?_, rfl⟩
  ext y
  change y ∈ offers F univ x ↔ F.Adj x y
  exact mem_filter.trans (and_iff_right (mem_univ _))

def Impact (p : ℝ) (e : W ↪ V) (Y : Finset W) (D : Finset V) : Prop :=
  (((restrictTo e D) ∩ Y).card : ℝ) ≤ 5 * p * D.card ∧
  ((D.card : ℝ) ≤ 2000 * (restrictTo e D).card →
    p * (restrictTo e D).card / 2 ≤ (((restrictTo e D) ∩ Y).card : ℝ))

def DegreeBounds (p : ℝ) (f : ℕ) (F : SimpleGraph W) (Y : Finset W) : Prop :=
  ∀ x, p * f / 2 ≤ ((offers F Y x).card : ℝ) ∧ ((offers F Y x).card : ℝ) ≤ 5 * p * f

variable {p : ℝ} {e : W ↪ V} {Y : Finset W}

omit [Fintype V] in
lemma impact_of_bounds (h : ListBounds p (rowsAt B C F e) (lengths B C W f) Y) :
    ∀ D ∈ B ∪ C, Impact p e Y D := by
  intro D hd
  rcases hd with hd | hd
  · exact h (.inl (.inl ⟨D, hd⟩))
  · exact h (.inl (.inr ⟨D, hd⟩))

omit [Fintype V] in
lemma degree_of_bounds (h : ListBounds p (rowsAt B C F e) (lengths B C W f) Y)
    (hd : ∀ x, (F.neighborSet x).ncard = f) : DegreeBounds p f F Y := by
  intro x
  have he : (offers F univ x) ∩ Y = offers F Y x := by ext; simp [offers, and_comm]
  have h₁ := h (.inr x)
  change (((offers F univ x) ∩ Y).card : ℝ) ≤ 5 * p * f ∧
    ((f : ℝ) ≤ 2000 * (offers F univ x).card →
      p * (offers F univ x).card / 2 ≤ (((offers F univ x) ∩ Y).card : ℝ)) at h₁
  rw [he, Join.offers_card F univ, coe_univ, Set.inter_univ, hd] at h₁
  exact ⟨h₁.2 (by linarith [Nat.cast_nonneg (α := ℝ) f]), h₁.1⟩

end

end Chvatal.Modules
