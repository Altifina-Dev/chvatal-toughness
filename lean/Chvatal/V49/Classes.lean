import Chvatal.V49.Layout
import Chvatal.Modules.Classes

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {C : Type v} [Fintype C] {p : C → ℝ} {a : ℝ} {ℓ : ℕ}
    {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}} (L : Layout G H l r)

private lemma loss {W : Type*} [DecidableEq W] (S A M : Finset W) (hm : M.card ≤ 2) :
    (S ∩ A).card ≤ (S ∩ (A \ M)).card + 2 := by
  have he : S ∩ (A \ M) = (S ∩ A) \ M := by ext; simp [and_assoc]
  rw [he, ← card_sdiff_add_card_inter (S ∩ A) M]
  exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans hm) _

/-- Deleting the two specified vertices still leaves at least half the
neighbors in every local factor row. -/
lemma free_after (Marked : Finset L.EVertex) (hm : Marked.card ≤ 2)
    (hf : 20 ≤ r.f) (x : L.EVertex) :
    r.f ≤ 2 * (offers L.localFactor univ x ∩ (L.free \ Marked)).card := by
  have he : offers L.localFactor univ x ∩ L.selected = offers L.localFactor L.selected x := by
    ext y
    simp [offers, and_comm]
  have hs : offers L.localFactor univ x \ L.selected = offers L.localFactor univ x ∩ L.free := by
    ext y
    simp [Layout.free, offers]
  have hh := card_sdiff_add_card_inter (offers L.localFactor univ x) L.selected
  rw [hs,he,factor_card L.outside.regular] at hh
  have hx : 20 * ((offers L.localFactor L.selected x).card : ℝ) ≤ r.f := by
    linarith only [(L.outside.localBounds x).2]
  have hy : 20 * (offers L.localFactor L.selected x).card ≤ r.f := by exact_mod_cast hx
  have := loss (offers L.localFactor univ x) L.free Marked hm
  omega

lemma classes (hgood : GoodRows L) (Marked : Finset L.EVertex) (hm : Marked.card ≤ 2)
    (hp : Probabilities p a) (h : Palette.{u,v} a p ℓ)
    (hl : ℓ ≤ r.e) (he : 80 ≤ r.e) (hf : ℓ ≤ r.f / 4000)
    (ha : r.f + 1 + r.f ≤ (r.f / 4000)^4)
    (b : C) (hb : p b = 1/4) : ∃ Y, L.Classes p Y b ∧ ∀ c, Disjoint (Y c) Marked := by
  let A := L.free \ Marked
  have hf₀ : 24000 ≤ r.f := by
    have hm' : 160 ≤ r.m := by have := r.outside.slots; omega
    have hb : 1 ≤ r.b := r.firstScale.pos.trans r.long
    exact le_trans (by decide : 24000 ≤ 4000 * 1 * 160)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hb) hm').trans r.load)
  let X := L.E \ L.selected.image (inclusion L.E)
  let B := initialRows L.factor X
  obtain ⟨J,hd,hj⟩ := L.outside.children
  let D := childLists J L.left
  have hx (x) (hx : x ∈ L.left) : J x ⊆ X := (hj x hx).2.trans (filter_subset _ _)
  have he' : r.e ≤ r.f := (by have := r.outside.slots; omega : r.e ≤ r.m).trans
    r.outside.maxLength
  have hB := remaining_bank L.degree L.outside.remaining
  have hD := child_bank hd (fun x hx ↦ (hj x hx).1) hl he'
  have hs := restricted hB hD h.pos hf (Nat.div_le_self _ _) ha
    L.outside.regular (inclusion L.E)
  have hrow (W : Finset V) (hw : W ⊆ X) :
      W.card ≤ (restrictTo (inclusion L.E) W ∩ A).card + 2 := by
    have h₀ := loss (restrictTo (inclusion L.E) W) L.free Marked hm
    rw [image_pullback] at h₀
    unfold Layout.free at h₀
    rw [complement_image, inter_eq_left.mpr hw] at h₀
    exact h₀
  have hfree (x : L.EVertex) :
      offers L.localFactor univ x ∩ A = offers L.localFactor A x := by
    ext; simp [offers, and_comm]
  have havail : ∀ i, lengths B D L.EVertex r.f i ≤
      2 * (rowsAt B D L.localFactor (inclusion L.E) i ∩ A).card := by
    rintro ((⟨_,x,rfl⟩ | ⟨_,x,hx',rfl⟩) | y)
    · change (offers L.factor X x).card ≤
        2 * (restrictTo (inclusion L.E) (offers L.factor X x) ∩ A).card
      have := hrow (offers L.factor X x) (filter_subset _ _)
      have hh : r.f ≤ 3000 * (offers L.factor X x).card := hgood x
      omega
    · change (J x).card ≤ 2 * (restrictTo (inclusion L.E) (J x) ∩ A).card
      have := hrow _ (hx x hx')
      have hh := (hj x hx').1
      omega
    · change r.f ≤ 2 * (offers L.localFactor univ y ∩ A).card
      exact free_after L Marked hm (by omega) y
  obtain ⟨Y,hy,hy',hc⟩ := color_lists h hs havail
  have sub (c : C) : Y c ⊆ L.free := (hy c).trans sdiff_subset
  have dis (c : C) : Disjoint (Y c) Marked := Disjoint.mono_left (hy c) sdiff_disjoint
  have hsub (c : C) : (Y c).image (inclusion L.E) ⊆ X := by
    unfold X
    rw [← complement_image]
    exact image_subset_image (sub c)
  have hkeep (W) (hw : W ∈ B ∪ D) (hw' : W ⊆ X) (c) :
      p c * ((W.card : ℝ) - 2) / 2 ≤ ((W ∩ (Y c).image (inclusion L.E)).card : ℝ) := by
    have hh : p c * (restrictTo (inclusion L.E) W ∩ A).card / 2 ≤
        ((restrictTo (inclusion L.E) W ∩ Y c).card : ℝ) := by
      rcases hw with hw|hw
      · exact (hc (.inl (.inl ⟨W,hw⟩)) c).1
      · exact (hc (.inl (.inr ⟨W,hw⟩)) c).1
    rw [image_pullback (Y c)] at hh
    refine le_trans ?_ hh
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (hp.pos.le.trans (hp.lower c))
    rw [sub_le_iff_le_add]
    exact_mod_cast hrow W hw'
  refine ⟨Y,⟨sub,hy',?_,?_,?_⟩,dis⟩
  · intro c x
    have hh := hkeep (offers L.factor X x) (Or.inl ⟨x,rfl⟩) (filter_subset _ _) c
    have hi : offers L.factor X x ∩ (Y c).image (inclusion L.E) =
        offers L.factor ((Y c).image (inclusion L.E)) x := by
      ext z
      exact ⟨fun h ↦ mem_filter.mpr ⟨(mem_inter.mp h).2,
        (mem_filter.mp (mem_inter.mp h).1).2⟩, fun h ↦ mem_inter.mpr
        ⟨filter_subset_filter _ (hsub c) h, (mem_filter.mp h).1⟩⟩
    rw [hi] at hh
    have h₀ : (r.f : ℝ) ≤ 4000 * (((offers L.factor X x).card : ℝ) - 2) := by
      have hh' : (r.f : ℝ) ≤ 3000 * (offers L.factor X x).card := by
        exact_mod_cast hgood x
      have hl' : (24000 : ℝ) ≤ r.f := by exact_mod_cast hf₀
      linarith only [hh',hl']
    linarith only [hh,mul_le_mul_of_nonneg_left h₀ (hp.pos.le.trans (hp.lower c))]
  · intro c x
    have hh := hc (.inr x) c
    change p c * (offers L.localFactor univ x ∩ A).card / 2 ≤
      ((offers L.localFactor univ x ∩ Y c).card : ℝ) ∧
        ((offers L.localFactor univ x ∩ Y c).card : ℝ) ≤
          2 * p c * (offers L.localFactor univ x ∩ A).card at hh
    have hi : offers L.localFactor univ x ∩ Y c = offers L.localFactor (Y c) x := by
      ext; simp [offers, and_comm]
    have h₀ : (r.f : ℝ) ≤ 2 * (offers L.localFactor A x).card := by
      have hh' := free_after L Marked hm (by omega) x
      rw [hfree] at hh'
      exact_mod_cast hh'
    have h₁ : (offers L.localFactor A x).card ≤ r.f :=
      (card_le_card (filter_subset_filter _ (subset_univ A))).trans
        (factor_card L.outside.regular x).le
    have h₂ := hp.pos.le.trans (hp.lower c)
    rw [hfree,hi] at hh
    refine ⟨?_,hh.2.trans ?_⟩
    · linarith only [hh.1,mul_le_mul_of_nonneg_left h₀ h₂]
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (by positivity)
  · refine reserve_children hd (fun x h ↦ (hj x h).2.trans
      (filter_subset_filter _ (subset_univ _))) ?_
    intro x h
    have hh := hkeep (J x) (Or.inr ⟨x,h,rfl⟩) (hx x h) b
    rw [hb, (hj x h).1] at hh
    have h' : (80:ℝ) ≤ r.e := by exact_mod_cast he
    have hh' : (5:ℝ) ≤ (J x ∩ (Y b).image (inclusion L.E)).card := by linarith
    exact_mod_cast hh'

end

end Chvatal.V49
