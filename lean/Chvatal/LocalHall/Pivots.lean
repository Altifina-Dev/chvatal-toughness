import Chvatal.Cells.Private

/-!
# Private neighbors near a set of names

Allow a different forbidden vertex at each parent. Edges with that
target lie in a two-vertex set, so local sparsity bounds their number.
The same assignment then works simultaneously at all the parents.
-/

noncomputable section

namespace Chvatal.LocalHall

open Finset Cells
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {L b D d u v z : ℝ} {M p r a : ℕ}

def Density (tail head : E → V) (M : ℕ) (L : ℝ) : Prop :=
  ∀ X : Finset V, X.card ≤ M →
    ({e | tail e ∈ X ∧ head e ∈ X}.ncard : ℝ) ≤ L * X.card

omit [Fintype V] in
theorem Density.multiplicity {tail head : E → V} (h : Density tail head M L)
    (hM : 2 ≤ M) (hL : 0 ≤ L) (x y : V) :
    ({e | tail e = x ∧ head e = y}.ncard : ℝ) ≤ 2 * L := by
  let X : Finset V := {x,y}
  have hh : X.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have he : {e | tail e = x ∧ head e = y} ⊆ {e | tail e ∈ X ∧ head e ∈ X} := by
    rintro e ⟨he, he'⟩
    simp [he, he', X]
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard he)).trans ((h X (hh.trans hM)).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hL

omit [Fintype E] in
theorem near_count (K : Access V) (N Y : Set V)
    (hK : ∀ x, ((K.ball x a).card : ℝ) ≤ v) (hv : 0 ≤ v)
    (hy : Y ⊆ K.near N a)
    (hn : ∀ x, ((N ∩ ↑(K.ball x (r+a))).ncard : ℝ) ≤ u)
    (x : V) : ((Y ∩ ↑(K.ball x r)).ncard : ℝ) ≤ u * v := by
  let W := (N ∩ ↑(K.ball x (r+a))).toFinite.toFinset
  let A (q : V) := K.ball q a
  have he : (W.card : ℝ) ≤ u := by
    unfold W
    rw [← Set.ncard_eq_toFinset_card]
    exact hn x
  have hh : Y ∩ ↑(K.ball x r) ⊆ (↑(W.biUnion A) : Set V) := by
    rintro y ⟨h, hx⟩
    obtain ⟨q, hq, hy⟩ := hy h
    exact mem_biUnion.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr
      ⟨hq, K.triangle hx (K.symmetric hy)⟩, hy⟩
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hh)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun q _ => hK q)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he hv

/-- Lists with a prohibited target, possibly equal to the parent if
there is no prohibition. -/
theorem avoiding (tail head : E → V) (K : Access V) (Y : Set V) (ban : V → V)
    (hM : 2 ≤ M) (hK : ∀ x, (K.ball x r).card ≤ M)
    (harc : ∀ e, head e ∈ K.step (tail e)) (hsp : Density tail head M L)
    (hdeg : ∀ y ∈ Y, D ≤ ({e | tail e = y}.ncard : ℝ))
    (hL : 0 < L) (hb : 2 ≤ b) (hD : 2 * L * (p + 1 : ℝ) * b ≤ D - 2*L)
    (hsmall : ∀ x, ((Y ∩ ↑(K.ball x r)).ncard : ℝ) < b ^ (r - 1) / 2) :
    ∃ a : ↥Y × Fin p ↪ V, ∀ u, a u ≠ ban u.1.val ∧ ∃ e, tail e = u.1.val ∧ head e = a u := by
  let F := {e : E | head e ≠ ban (tail e)}
  let f (e : F) := tail e.val
  let g (e : F) := head e.val
  have hlist (y) (hy : y ∈ Y) : D - 2 * L ≤ ({e | f e = y}.ncard : ℝ) := by
    let A := {e : F | f e = y}
    let B := {e | tail e = y ∧ head e = ban y}
    have hs : {e | tail e = y} ⊆ Subtype.val '' A ∪ B := by
      intro e he
      change tail e = y at he
      by_cases h : head e = ban y
      · exact Or.inr ⟨he, h⟩
      · exact Or.inl ⟨⟨e, by simpa [F, he] using h⟩, he, rfl⟩
    have hc := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
    have he := (hdeg y hy).trans (Nat.cast_le.mpr hc)
    rw [Nat.cast_add] at he
    exact (sub_le_iff_le_add.mpr (he.trans (add_le_add le_rfl
      (hsp.multiplicity hM hL.le y (ban y)))))
  have hs : Sparse f g K.ball r L := by
    intro x S hx
    refine le_trans ?_ (hsp S ((card_le_card hx).trans (hK x)))
    exact Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ he => he)
      Subtype.val_injective.injOn)
  obtain ⟨a, ha⟩ := assign f g Y K.ball (fun x => K.center x 0) K.ball_mono
    (fun _ _ e he => K.step_ball.mpr ⟨_, he, harc e.val⟩)
    (fun _ _ e he => K.step_ball.mpr ⟨_, he, K.symm _ _ (harc e.val)⟩)
    hlist hs hL hb hD hsmall
  refine ⟨a, fun u => ?_⟩
  obtain ⟨e, he, he'⟩ := ha u
  refine ⟨?_, e.val, he, he'⟩
  rw [← he, ← he']
  exact e.property

end Chvatal.LocalHall
