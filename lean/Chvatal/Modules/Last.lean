import Chvatal.Modules.Sparse
import Chvatal.Modules.Extract
import Chvatal.Cells.Independent

/-!
# The level after the last patch step

No patch remains available. On every subset of the unassigned
vertices this bounds all spanning subgraphs of maximum degree f.
The bounded-degree local independence lemma therefore applies.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V W : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {X : Set V} {A : Levels V} {H : ℕ → ℕ} {l b f : ℕ}

omit [Fintype V] in
lemma embedded_volume [Fintype W] (e : W ↪ V) (K : SimpleGraph W) :
    volume (K.map e) (univ.image e) = 2 * K.edgeSet.ncard ∧
    ∀ x : W, (offers (K.map e) (univ.image e) (e x)).card = (K.neighborSet x).ncard := by
  have hh (x : W) : (offers (K.map e) (univ.image e) (e x)).card = (K.neighborSet x).ncard := by
    have hs : e '' K.neighborSet x ⊆ (↑(univ.image e) : Set V) := by
      rintro _ ⟨y, _, rfl⟩
      exact mem_image.mpr ⟨y, mem_univ _, rfl⟩
    rw [Join.offers_card, neighborSet_map, Set.inter_eq_self_of_subset_left hs,
      Set.ncard_image_of_injective _ e.injective]
  refine ⟨?_, hh⟩
  have hd (x : W) : (K.neighborSet x).ncard = K.degree x := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  unfold volume
  rw [sum_image e.injective.injOn, sum_congr rfl (fun x _ ↦ (hh x).trans (hd x)),
    K.sum_degrees_eq_twice_card_edges, ← Nat.card_coe_set_eq, K.edgeFinset_card,
    Nat.card_eq_fintype_card]

omit [Fintype V] in
lemma no_patch_on [Finite W] (e : W ↪ V) (K : SimpleGraph W)
    (hkg : ∀ x y, K.Adj x y → G.Adj (e x) (e y))
    (hdeg : ∀ x, (K.neighborSet x).ncard ≤ f) (hf : 4*b ≤ f)
    (hno : ∀ D : Finset V, (∀ v ∈ D, ∃ x, e x = v) → ¬ Patch G b f D) :
    4 * K.edgeSet.ncard ≤ f * Nat.card W := by
  let := Fintype.ofFinite W
  let Y := univ.image e
  have hsub : K.map e ≤ G := by
    intro x y he
    obtain ⟨z, w, hz, rfl, rfl⟩ := (map_adj e K x y).mp he
    exact hkg z w hz
  obtain ⟨he, h⟩ := embedded_volume e K
  have hmax : ∀ x ∈ Y, (offers (K.map e) Y x).card ≤ f := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact (h z).le.trans (hdeg z)
  by_contra! hh
  have hY : Y.card = Nat.card W := by
    unfold Y
    rw [card_image_of_injective _ e.injective, card_univ, Nat.card_eq_fintype_card]
  have hv : 2 * (b : ℝ) * Y.card < (volume (K.map e) Y : ℝ) := by
    change 2 * (b : ℝ) * Y.card < (volume (K.map e) (univ.image e) : ℝ)
    rw [hY, he]
    have hn : 2 * b * Nat.card W < 2 * K.edgeSet.ncard := by
      linarith only [hh, Nat.mul_le_mul_right (Nat.card W) hf]
    exact_mod_cast hn
  obtain ⟨D, hd, hp⟩ := dense_patch (by simp : b = ⌈(b : ℝ)⌉₊) hsub hmax hv
  apply hno D _ hp
  intro v hv
  obtain ⟨x, _, he⟩ := mem_image.mp (hd hv)
  exact ⟨x, he⟩

theorem last_level (hc : A.Closed G H b f l) (hn : Nat.card V ≤ H l)
    (hf : 0 < f) (hb : 4*b ≤ f) (hx : ∀ x ∈ X, l < A.level x) :
    HasIndependent G X (2*f) := by
  have hl : Cuts.LocalIndependence (G.induce X) f X.ncard := by
    apply Cells.local_independence hf
    intro U _ K hs hd
    let e : ↥U ↪ V := ⟨fun v ↦ v.val.val, fun _ _ he ↦ Subtype.ext (Subtype.ext he)⟩
    rw [← Nat.card_coe_set_eq]
    refine no_patch_on e K (fun _ _ h ↦ hs h) hd hb ?_
    intro D he
    refine hc.stopPatch D ?_ ?_
    · intro v hv
      obtain ⟨x, rfl⟩ := he _ hv
      exact mem_filter.mpr ⟨mem_univ _, hx _ x.val.property⟩
    · rw [Nat.card_eq_fintype_card] at hn
      exact (card_le_univ D).trans hn
  obtain ⟨I, -, hi, hs⟩ := hl Set.univ (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
  refine ⟨Subtype.val '' I, ?_, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · apply G.isIndepSet_iff.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he hxy
    exact (G.induce X).isIndepSet_iff.mp hi hx hy
      (fun hh ↦ he (congrArg Subtype.val hh)) hxy
  · rw [Set.ncard_univ, Nat.card_coe_set_eq] at hs
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective]

end

end Chvatal.Modules
