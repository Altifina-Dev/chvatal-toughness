import Chvatal.Cells.Independent

/-!
# Universal sparsity on a module

A graph of maximum degree at most f on a subset of marks can be
extended to the whole module by isolated vertices. The same universal
sparsity hypothesis therefore controls the factor and all the test
graphs for the local independence bound.
-/

namespace Chvatal.Cells

open SimpleGraph

variable {V Y : Type*} [Finite V] [Finite Y] {J : SimpleGraph V} {f m : ℕ} {γ : ℝ}

def Universal (J : SimpleGraph V) (f m : ℕ) (γ : ℝ) : Prop :=
  ∀ F ≤ J, (∀ v, (F.neighborSet v).ncard ≤ f) →
    ∀ X : Set V, X.ncard ≤ m → ((F.induce X).edgeSet.ncard : ℝ) ≤ γ * f * X.ncard

omit [Finite V] in
theorem Universal.mapped (h : Universal J f m γ) (e : Y ↪ V)
    (H : SimpleGraph Y) (hle : ∀ ⦃x y⦄, H.Adj x y → J.Adj (e x) (e y))
    (hdeg : ∀ y, (H.neighborSet y).ncard ≤ f) (hn : Nat.card Y ≤ m) :
    (H.edgeSet.ncard : ℝ) ≤ γ * f * Nat.card Y := by
  let F := H.map e
  have hsub : F ≤ J := by
    intro x y he
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj e H x y).mp he
    exact hle huv
  have hd (x) : (F.neighborSet x).ncard ≤ f := by
    by_cases h : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := h
      rw [show F = H.map e from rfl, neighborSet_map]
      exact le_trans Set.ncard_image_le (hdeg y)
    · have he : F.neighborSet x = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨u, _, _, hu, _⟩ := (map_adj e H x y).mp hy
        exact h ⟨u, hu⟩
      simp [he]
  have hc := Set.ncard_range_of_injective e.injective
  have hu := h F hsub hd (Set.range e) (hc.le.trans hn)
  rw [hc] at hu
  let φ : H →g F.induce (Set.range e) := {
    toFun := fun x => ⟨e x, x, rfl⟩
    map_rel' := fun {_ _} a => map_adj_apply.mpr a }
  have hi : Function.Injective φ := fun _ _ he => e.injective (congrArg Subtype.val he)
  have he := Nat.card_le_card_of_injective _ (Hom.mapEdgeSet.injective φ hi)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at he
  exact (Nat.cast_le.mpr he).trans hu

theorem Universal.marks (h : Universal J f m γ) (hγ : γ ≤ 1 / 4) (R : Set V)
    (X : Set R) (hx : X.ncard ≤ m) (H : SimpleGraph X) (hle : H ≤ (J.induce R).induce X)
    (hdeg : ∀ x, (H.neighborSet x).ncard ≤ f) : 4 * H.edgeSet.ncard ≤ f * X.ncard := by
  let e : ↥X ↪ V := ⟨fun x => x.val.val, fun _ _ hh => Subtype.ext (Subtype.ext hh)⟩
  have he := h.mapped e H (fun _ _ ha => hle ha) hdeg (by rwa [Nat.card_coe_set_eq])
  rw [Nat.card_coe_set_eq] at he
  have hh : 4 * (H.edgeSet.ncard : ℝ) ≤ f * (X.ncard : ℝ) := by
    linarith only [he, mul_le_mul_of_nonneg_right hγ
      (show 0 ≤ (f : ℝ) * X.ncard by positivity)]
  exact_mod_cast hh

end Chvatal.Cells
