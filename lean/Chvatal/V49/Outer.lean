import Chvatal.Modules.Selections

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {X B : Finset V} {m ℓ f k t Q ρ : ℕ}

omit [Fintype V] in
/-- The second draw occupies at most one twentieth of an original row.
We save this slack for later deletion of the two endpoints. -/
lemma available_rows {U : Finset ↥(↑X : Set V)}
    (hy : DegreeBounds (1 / 1000) f F X)
    (hi : ∀ D ∈ initialRows F X, Impact (1/100) (inclusion X) U D) (x : V) :
    f ≤ 3000 * (offers F (X \ U.image (inclusion X)) x).card := by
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

  have hs : offers F (X \ R) x = offers F X x \ R := by
    ext v
    simp only [offers, mem_filter, mem_sdiff]
    exact and_right_comm
  have hc := card_sdiff_add_card_inter (offers F X x) R
  rw [he] at hc
  have h₀' : f ≤ 2000 * (offers F X x).card := by exact_mod_cast h₀
  have h₁ : 20 * (offers F R x).card ≤ (offers F X x).card := by
    have hh' : 20 * ((offers F R x).card : ℝ) ≤ (offers F X x).card := by
      linarith only [hh.1]
    exact_mod_cast hh'
  rw [hs]
  omega

theorem choose_outer (h : InnerData.{u} (1/100) ℓ f m k t Q ρ)
    (ht : Tough (G.induce (↑X : Set V)) t) (hn : 2*t+1 ≤ X.card)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (hy : DegreeBounds (1 / 1000) f F X)
    (hch : Modules.Children G B X m) :
    ∃ (L : SimpleGraph ↥(↑X : Set V)) (U : Finset ↥(↑X : Set V)),
      Inner G F X B L U (1/100) f k Q ρ ∧
        (∀ x, f ≤ 3000 * (offers F (X \ U.image (inclusion X)) x).card) := by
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
      (childLists J B) U (1/100) f Q ρ) : Inner G F X B L U (1/100) f k Q ρ :=
    ⟨hs, hdeg, hu.degree,
      fun x ↦ (initial_row_estimate h.pos h.cap hd hy
        (fun D hD ↦ hu.impact D (Or.inl hD)) x).1,
      fun x ↦ (initial_row_estimate h.pos h.cap hd hy
        (fun D hD ↦ hu.impact D (Or.inl hD)) x).2,
      trim hj hj' h.cap h.slots (fun D hD ↦ hu.impact D (Or.inr hD)), hu.tough, hu.expand⟩
  obtain ⟨U, hu⟩ := draw_single h.pos h.prob h.scale h.ready h.minimum hf
    h.budget hb hc (inclusion X) ht ho hs hdeg
  exact ⟨L, U, hh U hu, available_rows hy (fun D hD ↦ hu.impact D (Or.inl hD))⟩

end

end Chvatal.V49
