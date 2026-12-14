import Chvatal.Modules.Plus

/-!
# Choosing inside a first set

This step is common to the second choice in E and the second
choice in a module. It simultaneously gives old factor bounds,
new factor bounds and disjoint children in the complement.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {X B : Finset V} {m ℓ f k t Q ρ : ℕ} {p c c' : ℝ}

def initialRows (F : SimpleGraph V) (X : Finset V) := Set.range (offers F X)

lemma initial_bank (hd : ∀ x, (F.neighborSet x).ncard = f)
    (hy : DegreeBounds (1 / 1000) f F X) : Bank (initialRows F X) (f / 2000) f f := by
  have he : initialRows F X = rows (offers F X) (f / 2000) := by
    ext D
    constructor
    · rintro ⟨x, rfl⟩
      have hh : (f : ℝ) ≤ 2000 * (offers F X x).card := by linarith [(hy x).1]
      have h : f ≤ 2000 * (offers F X x).card := by exact_mod_cast hh
      exact ⟨x, show f / 2000 ≤ (offers F X x).card by omega, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  rw [he]
  apply bank_rows
  · intro x
    exact (card_le_card (filter_subset_filter _ (subset_univ X))).trans (factor_card hd x).le
  · intro x
    refine (card_le_card ?_).trans (factor_card hd x).le
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hy).2).2.symm⟩

lemma initial_row_estimate {U : Finset ↥(↑X : Set V)} (hp : 0 < p) (hcap : 5*p ≤ 1/2)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (hy : DegreeBounds (1 / 1000) f F X)
    (hi : ∀ D ∈ initialRows F X, Impact p (inclusion X) U D) (x : V) :
    (p * f / 4000 ≤ ((offers F (U.image (inclusion X)) x).card : ℝ) ∧
      ((offers F (U.image (inclusion X)) x).card : ℝ) ≤ 5 * p * f) ∧
      f ≤ 4000 * (offers F (X \ U.image (inclusion X)) x).card := by
  let R := U.image (inclusion X)
  have hr : R ⊆ X := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact w.property
  have he : offers F X x ∩ R = offers F R x := by
    ext v
    exact ⟨fun h ↦ mem_filter.mpr ⟨(mem_inter.mp h).2,
      (mem_filter.mp (mem_inter.mp h).1).2⟩, fun h ↦ mem_inter.mpr
      ⟨filter_subset_filter _ hr h, (mem_filter.mp h).1⟩⟩
  have hh := impact_ambient (hi _ ⟨x, rfl⟩)
  rw [he, inter_eq_left.mpr (show offers F X x ⊆ X from filter_subset _ _)] at hh
  have h₀ : (f : ℝ) ≤ 2000 * (offers F X x).card := by linarith [(hy x).1]
  have h₁ : (offers F X x).card ≤ f :=
    (card_le_card (filter_subset_filter _ (subset_univ X))).trans (factor_card hd x).le
  have h₂ := hh.2 (by linarith [Nat.cast_nonneg (α := ℝ) (offers F X x).card])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith only [h₂, mul_le_mul_of_nonneg_left h₀ hp.le]
  · exact hh.1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (by positivity))
  · have hs : offers F (X \ R) x = offers F X x \ R := by
      ext v
      simp only [offers, mem_filter, mem_sdiff]
      exact and_right_comm
    have hc := card_sdiff_add_card_inter (offers F X x) R
    rw [he] at hc
    have hr' : 2 * ((offers F R x).card : ℝ) ≤ (offers F X x).card := by
      linarith only [hh.1, mul_le_mul_of_nonneg_right hcap
        (Nat.cast_nonneg (offers F X x).card)]
    have h₀' : f ≤ 2000 * (offers F X x).card := by exact_mod_cast h₀
    have hh' : 2 * (offers F R x).card ≤ (offers F X x).card := by exact_mod_cast hr'
    rw [hs]
    omega

structure InnerData (p : ℝ) (ℓ f m k t Q ρ : ℕ) : Prop where
  pos : 0 < p
  prob : p ≤ 1
  cap : 5 * p ≤ 1/2
  scale : Scale.{u,u,u} pos prob ℓ
  ready : Ready p ℓ f Q ρ t
  slots : 2*k ≤ m
  long : ℓ ≤ m
  maxLength : m ≤ f
  minimum : ℓ ≤ f / 2000
  budget : f + 1 + f ≤ (f / 2000)^4
  prescribed : 1 ≤ Q
  even : Even f
  factor : 2 * f * (2 * f + 1) + 2*f ≤ t

structure Inner (G F : SimpleGraph V) (X B : Finset V)
    (L : SimpleGraph ↥(↑X : Set V)) (U : Finset ↥(↑X : Set V))
    (p : ℝ) (f k Q ρ : ℕ) : Prop where
  sub : L ≤ G.induce (↑X : Set V)
  regular : ∀ x, (L.neighborSet x).ncard = f
  localBounds : DegreeBounds p f L U
  original : ∀ x, p * f / 4000 ≤ ((offers F (U.image (inclusion X)) x).card : ℝ) ∧
    ((offers F (U.image (inclusion X)) x).card : ℝ) ≤ 5 * p * f
  remaining : ∀ x, f ≤ 4000 * (offers F (X \ U.image (inclusion X)) x).card
  children : Children G B (X \ U.image (inclusion X)) k
  tough : Tough ((G.induce (↑X : Set V)).induce (↑U : Set ↥(↑X : Set V))) Q
  expand : Expands (G.induce (↑X : Set V)) U ρ

theorem choose_inner (h : InnerData.{u} p ℓ f m k t Q ρ)
    (hx : Extra.{u} p c c' ℓ)
    (ht : Tough (G.induce (↑X : Set V)) t) (hn : 2*t+1 ≤ X.card)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (hy : DegreeBounds (1 / 1000) f F X)
    (hch : Children G B X m) :
    ∃ (L : SimpleGraph ↥(↑X : Set V)) (U : Finset ↥(↑X : Set V)),
      Inner G F X B L U p f k Q ρ ∧
        (Power (G.induce (↑X : Set V)) (1/2) c →
          Power ((G.induce (↑X : Set V)).induce (↑U : Set ↥(↑X : Set V))) (1/4) c') := by
  let K := G.induce (↑X : Set V)
  have ho : 2*t+1 ≤ Nat.card ↥(↑X : Set V) := by
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hl := h.long.trans h.maxLength
  obtain ⟨L, hs, hdeg⟩ := ht.even_factor ho (h.scale.pos.trans hl) h.even h.factor
  obtain ⟨J, hj, hj'⟩ := hch
  have hb := initial_bank hd hy
  have hf : f / 2000 ≤ f := Nat.div_le_self _ _
  have hc := child_bank hj (fun x hx ↦ (hj' x hx).1) h.long h.maxLength
  have hh (U) (hu : OneDraw K L (inclusion X) (initialRows F X)
      (childLists J B) U p f Q ρ) : Inner G F X B L U p f k Q ρ :=
    ⟨hs, hdeg, hu.degree,
      fun x ↦ (initial_row_estimate h.pos h.cap hd hy
        (fun D hD ↦ hu.impact D (Or.inl hD)) x).1,
      fun x ↦ (initial_row_estimate h.pos h.cap hd hy
        (fun D hD ↦ hu.impact D (Or.inl hD)) x).2,
      trim hj hj' h.cap h.slots (fun D hD ↦ hu.impact D (Or.inr hD)), hu.tough, hu.expand⟩
  by_cases hp : Power K (1/2) c
  · obtain ⟨U, hu, hp'⟩ := draw_single_power h.pos h.prob h.scale h.ready hx h.prescribed h.minimum
      hf h.budget hb hc (inclusion X) ht ho hs hdeg (Or.inr rfl) hp
    rw [show (1:ℝ)/2 - 1/4 = 1/4 by norm_num] at hp'
    exact ⟨L, U, hh U hu, fun _ ↦ hp'⟩
  · obtain ⟨U, hu⟩ := draw_single h.pos h.prob h.scale h.ready h.minimum hf
      h.budget hb hc (inclusion X) ht ho hs hdeg
    exact ⟨L, U, hh U hu, fun hp' ↦ (hp hp').elim⟩

/-- Within one module, take a maximal collection of cores.
The auxiliary first choice supplies each vertex not covered by
a core with m candidate neighbors. -/
theorem Plus.cores {s n : ℕ} (h : Plus G F X f Q ρ c)
    (ht : Tough G t) (ho : 2*t+1 ≤ Nat.card V)
    (hs : 2 * (n + 2*s) < t) (hn : 0 < n) (hr : m * (n + 2*s) ≤ ρ) :
    ∃ (D : Set (Set V)) (B : Finset V), Packed (Core G n s) (↑X : Set V)ᶜ D ∧
      D.Nonempty ∧ (↑B : Set V) = (↑X : Set V)ᶜ \ ⋃₀ D ∧ Children G B X m := by
  obtain ⟨D,hD⟩ := pack (Core G n s) (↑X : Set V)ᶜ
  let B := ((↑X : Set V)ᶜ \ ⋃₀ D).toFinset
  have he : (↑B : Set V) = (↑X : Set V)ᶜ \ ⋃₀ D := Set.coe_toFinset _
  have hx : Nat.card V ≤ 2 * (↑X : Set V)ᶜ.ncard := by
    have hh := (↑X : Set V).ncard_add_ncard_compl
    rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hh
    rw [Nat.card_eq_fintype_card]
    have := h.size.2
    omega
  exact ⟨D, B, hD, hD.core_nonempty hn ht ho hx hs, he,
    core_lists h.expand hD hn he.subset hr⟩

end

end Chvatal.Modules
