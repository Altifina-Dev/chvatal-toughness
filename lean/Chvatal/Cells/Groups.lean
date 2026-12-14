import Chvatal.Cells.Projection

/-!
# Grouping marks and bounding degrees in the projected tree

An injection into a product of two finite ordinals gives a partition
of each label fiber into bounded groups. At every label the incident
tree edges then use distinct groups.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} [Fintype V] {label : V → K} {m g : ℕ}

def group (label : V → K) (color : V → Fin m) (x : V) : Finset V :=
  univ.filter fun y => label y = label x ∧ color y = color x

theorem groups (h : ∀ k, {v | label v = k}.ncard ≤ m * g) :
    ∃ color : V → Fin m, ∀ x, (group label color x).card ≤ g := by
  let X (k : K) := {v | label v = k}
  have hh (k) : Nonempty (X k ↪ Fin m × Fin g) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h k
  let e (k) := Classical.choice (hh k)
  let f (v) := e (label v) ⟨v, rfl⟩
  let color (v) := (f v).1
  refine ⟨color, fun x => ?_⟩
  have he {k v} (h : label v = k) : f v = e k ⟨v, h⟩ := by subst k; rfl
  have hi : Set.InjOn (fun v => (f v).2) ↑(group label color x) := by
    intro v hv w hw heq
    obtain ⟨hv', hc⟩ := (mem_filter.mp hv).2
    obtain ⟨hw', hd⟩ := (mem_filter.mp hw).2
    have hh : f v = f w := Prod.ext (hc.trans hd.symm) heq
    rw [he hv', he hw'] at hh
    exact congrArg Subtype.val ((e _).injective hh)
  have hc := card_le_card_of_injOn _ (t := univ) (fun _ _ => mem_univ _) hi
  simpa using hc

theorem groups_scaled {B : ℕ} {b : ℝ} (hb : 200 ≤ b)
    (hu : ∀ k, ({v | label v = k}.ncard : ℝ) ≤ B * b) :
    ∃ color : V → Fin (201 * B), ∀ x, ((group label color x).card : ℝ) ≤ b / 100 := by
  let g := ⌊b / 100⌋₊
  have hh : b ≤ 201 * (g : ℝ) := by
    have h : b / 100 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hc (k) : {v | label v = k}.ncard ≤ (201 * B) * g := by
    have hp : (B : ℝ) * b ≤ 201 * B * (g : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) B)]
    exact_mod_cast (hu k).trans hp
  obtain ⟨color, hg⟩ := groups hc
  exact ⟨color, fun x => (Nat.cast_le.mpr (hg x)).trans (Nat.floor_le (by linarith))⟩

namespace Projected

variable {G : SimpleGraph V}

def incident (T : Finset (Projected G label)) (k : K) :=
  T.filter fun e => label e.val.1 = k ∨ label e.val.2 = k

theorem degree_bound (T : Finset (Projected G label)) (color : V → Fin m)
    (hfree : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ e.ends, ∀ y ∈ e'.ends,
      y ∉ group label color x) (k : K) :
    (incident T k).card ≤ m := by
  let v (e : Projected G label) := if label e.val.1 = k then e.val.1 else e.val.2
  have hh (e) (he : e ∈ incident T k) : e ∈ T ∧ v e ∈ e.ends ∧ label (v e) = k := by
    obtain ⟨he, he'⟩ := mem_filter.mp he
    refine ⟨he, ?_⟩
    unfold v
    split
    · exact ⟨mem_insert_self _ _, by assumption⟩
    · exact ⟨mem_insert_of_mem (mem_singleton_self _), he'.resolve_left (by assumption)⟩
  have hi : Set.InjOn (fun e => color (v e)) ↑(incident T k) := by
    intro e he f hf h
    obtain ⟨het, hev, hek⟩ := hh _ he
    obtain ⟨hft, hfv, hfk⟩ := hh _ hf
    by_contra hn
    exact hfree e het f hft hn _ hev _ hfv
      (mem_filter.mpr ⟨mem_univ _, hfk.trans hek.symm, h.symm⟩)
  have hc := card_le_card_of_injOn _ (t := univ) (fun _ _ => mem_univ _) hi
  simpa using hc

end Projected

end Chvatal.Cells
