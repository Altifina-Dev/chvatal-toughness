import Chvatal.Cells.Deletion
import Chvatal.Conflict

/-!
# A spanning tree of the projected labels

An edge of the projection remembers both end marks. We use both
orientations as labels. Since sharing a mark is a conflict, the chosen
tree uses at most one orientation. A conflict involving two edges has
at most four end marks. Their forbidden neighborhoods suffice for
the component count in the conflict-free spanning forest theorem.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph Conflict Cuts
open scoped Classical

variable {V K : Type*} (G : SimpleGraph V) (label : V → K)

abbrev Projected := {e : V × V // G.Adj e.1 e.2 ∧ label e.1 ≠ label e.2}

def projection : Multigraph K (Projected G label) :=
  ⟨fun e => label e.val.1, fun e => label e.val.2⟩

namespace Projected

variable {G label}

def ends (e : Projected G label) : Finset V := {e.val.1, e.val.2}

theorem ends_card (e : Projected G label) : e.ends.card = 2 := by
  simp [ends, e.property.1.ne]

variable (G label) (P : V → Finset V)

def conflicts (hs : ∀ x y, y ∈ P x → x ∈ P y) : Conflicts (Projected G label) where
  rel e f := e ≠ f ∧ ∃ x ∈ e.ends, ∃ y ∈ f.ends, y ∈ P x
  symm := by
    rintro e f ⟨h, x, hx, y, hy, hp⟩
    exact ⟨h.symm, y, hy, x, hx, hs _ _ hp⟩
  irrefl _ h := h.1 rfl

variable {G label}

def blocked (H : Finset (Projected G label × Projected G label)) : Finset V :=
  H.biUnion fun p => (p.1.ends ∪ p.2.ends).biUnion P

theorem blocked_bound {b : ℝ} (hb : 0 < b) (hP : ∀ x, ((P x).card : ℝ) ≤ b / 20)
    (H : Finset (Projected G label × Projected G label)) :
    ((blocked P H).card : ℝ) ≤ H.card * (4 * (b / 20)) := by
  let T (p : Projected G label × Projected G label) := p.1.ends ∪ p.2.ends
  have ht (p) : (T p).card ≤ 4 := by
    exact (card_union_le _ _).trans (by rw [ends_card, ends_card])
  have hh (p) : ((T p |>.biUnion P).card : ℝ) ≤ 4 * (b / 20) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ (fun x _ => hP x)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht p) (by positivity)
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_card_nsmul _ _ _ (fun p _ => hh p)).trans_eq (nsmul_eq_mul _ _)

theorem safe (hs : ∀ x y, y ∈ P x → x ∈ P y) (hr : ∀ x, x ∈ P x)
    (H : Finset (Projected G label × Projected G label))
    (e : Projected G label) (h : ∀ x ∈ e.ends, x ∉ blocked P H) :
    (conflicts G label P hs).Safe H e := by
  intro p hp
  have hh (f : Projected G label) (hf : f.ends ⊆ p.1.ends ∪ p.2.ends) :
      e ≠ f ∧ ¬ (conflicts G label P hs).rel e f := by
    constructor
    · rintro rfl
      have hx : e.val.1 ∈ e.ends := mem_insert_self _ _
      exact h _ hx (mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨_, hf hx, hr _⟩⟩)
    · rintro ⟨_, x, hx, y, hy, hxy⟩
      exact h _ hx (mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨_, hf hy, hs _ _ hxy⟩⟩)
  exact ⟨(hh _ subset_union_left).1, (hh _ subset_union_left).2, hh _ subset_union_right⟩

variable [Fintype V] [Fintype K]

omit [Fintype K] in
theorem class_bound {b : ℝ} (hb : ∀ k, b ≤ ({v | label v = k}.ncard : ℝ))
    (X : Finset (Projected G label)) (t : (projection G label).Components X) :
    b ≤ ({v | (projection G label).comp X (label v) = t}.ncard : ℝ) := by
  obtain ⟨k, rfl⟩ := (projection G label).comp_surjective _ t
  refine (hb k).trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_))
  exact fun v h => congrArg ((projection G label).comp X) h

/-- Component estimate for every deletion at end marks, including
extra projected edges left over after the deletion. -/
theorem count_bound {f L q : ℕ} {c b : ℝ} (hp : Power G (1 / 4) c)
    (hi : LocalIndependence G f L) (hf : 0 < f) (hq : 4 * f ≤ q)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hc : 0 < c) (hb : 0 < b) (hbc : b * c ≤ (L : ℝ) ^ (1 / 4 : ℝ))
    (hclass : ∀ k, b ≤ ({v | label v = k}.ncard : ℝ))
    (Y : Finset V) (X : Finset (Projected G label))
    (hs : ∀ e : Projected G label, (∀ x ∈ e.ends, x ∉ Y) → e ∈ X) :
    ((projection G label).count X : ℝ) * b ≤ b + 3 * Y.card := by
  let M := projection G label
  let p := fun x => M.comp X (label x)
  have he (x) (hx : x ∉ Y) (y) (hy : y ∉ Y) (h : G.Adj x y) : p x = p y := by
    by_cases hxy : label x = label y
    · exact congrArg (M.comp X) hxy
    let e : Projected G label := ⟨(x, y), h, hxy⟩
    have hh : e ∈ X := by
      refine hs e ?_
      intro z hz
      have h' : z = x ∨ z = y := by simpa [e, ends] using hz
      rcases h' with rfl | rfl
      · exact hx
      · exact hy
    exact M.comp_eq.mpr (Multigraph.Linked.edge hh)
  have hd := deletion hp hi hf hq hex hc hb hbc Y p (class_bound hclass X) he
  rwa [Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hd

/-- Given at most b/20 excluded partners at each mark, we can span
the labels by a tree whose distinct edges never use excluded partners. -/
theorem spanning [Nonempty K] {f L q : ℕ} {c b : ℝ} (hp : Power G (1 / 4) c)
    (hi : LocalIndependence G f L) (hf : 0 < f) (hq : 4 * f ≤ q)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hc : 0 < c) (hb : 0 < b) (hbc : b * c ≤ (L : ℝ) ^ (1 / 4 : ℝ))
    (hclass : ∀ k, b ≤ ({v | label v = k}.ncard : ℝ))
    (hs : ∀ x y, y ∈ P x → x ∈ P y) (hr : ∀ x, x ∈ P x)
    (hP : ∀ x, ((P x).card : ℝ) ≤ b / 20) :
    ∃ T : Finset (Projected G label), (projection G label).IsForest T ∧
      (∀ i j, (projection G label).Linked T i j) ∧
      ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ e.ends, ∀ y ∈ e'.ends, y ∉ P x := by
  let M := projection G label
  let C := conflicts G label P hs
  have hc₁ : M.count univ = 1 := by
    have hu := count_bound hp hi hf hq hex hc hb hbc hclass ∅
      (univ : Finset (Projected G label)) (fun e _ => mem_univ e)
    have hupper : (M.count univ : ℝ) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hb
      simpa [M] using hu
    have hl : 0 < M.count univ := Fintype.card_pos_iff.mpr
      ⟨M.comp univ (Classical.arbitrary K)⟩
    exact le_antisymm (by exact_mod_cast hupper) hl
  have hdel (H : Finset (Projected G label × Projected G label)) (_ : C.Valid H) :
      M.count (C.remaining H) ≤ M.count univ + H.card := by
    rw [hc₁]
    have hu := count_bound hp hi hf hq hex hc hb hbc hclass (blocked P H)
      (C.remaining H) (fun e he => mem_filter.mpr ⟨mem_univ _, safe P hs hr H e he⟩)
    have hblocked := blocked_bound P hb hP H
    have hh : (M.count (C.remaining H) : ℝ) ≤ 1 + H.card := by
      refine le_of_mul_le_mul_right ?_ hb
      unfold M
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H.card) hb.le]
    exact_mod_cast hh
  obtain ⟨T, ht, hfree⟩ := M.exists_conflict_free_spanning_forest C hdel
  have hspan := M.spanning_iff.mp ht
  have hsub : Subsingleton (M.Components T) :=
    Fintype.card_le_one_iff_subsingleton.mp (hspan.2.trans hc₁).le
  refine ⟨T, ht.forest, fun i j => M.comp_eq.mp (Subsingleton.elim _ _), ?_⟩
  intro e he f hf hne x hx y hy hxy
  exact hfree e he f hf ⟨hne, x, hx, y, hy, hxy⟩

end Projected

end Chvatal.Cells
