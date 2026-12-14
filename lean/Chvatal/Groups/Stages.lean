import Chvatal.Groups.Count

/-!
# Choosing the auxiliary sets in stages

At stage r all possible merges depend only on groups and lists with
strictly smaller parameters. We may therefore make a simultaneous
choice of lists after the family at stage r has been fixed.
-/

namespace Chvatal.Groups

open Finset
open scoped Classical

variable {V : Type*}

lemma merged_congr {F F' : Family V} {R R' : Lists V} {J r b : ℕ} {D : Set V}
    (hf : ∀ i < r, F i = F' i) (hr : ∀ i < r, R i = R' i) :
    Merged F R J r b D ↔ Merged F' R' J r b D := by
  unfold Merged
  refine exists_congr fun a ↦ exists_congr fun m ↦ and_congr_right fun h ↦
    and_congr_right fun he ↦ ?_
  have hmb := Nat.le_mul_of_pos_left b h.many
  have hb := h.positive
  have ha := h.smaller
  unfold Star
  rw [hf a (by omega), hf b (by omega), hr a (by omega), hr b (by omega)]

variable [Finite V]

/-- At each stage the eligible sets which are seeds or merges are
selected once each. The selector may depend on the entire stage. -/
theorem stages (J : ℕ) (eligible seed : ℕ → Set V → Prop)
    (pick : ℕ → Finset (Set V) → Set V → Set V) :
    ∃ (F : Family V) (R : Lists V),
      (∀ r D, D ∈ F r ↔ eligible r D ∧ (seed r D ∨ ∃ b, Merged F R J r b D)) ∧
      ∀ r, R r = pick r (F r) := by
  classical
  let build (r : ℕ) (H : ℕ → Finset (Set V)) :=
    ({D : Set V | eligible r D ∧ (seed r D ∨ ∃ b, Merged H (fun a ↦ pick a (H a)) J r b D)} : Set (Set V)).toFinite.toFinset
  let F : Family V := Nat.strongRec (fun r prev ↦
    build r (fun i ↦ if h : i < r then prev i h else ∅))
  let R : Lists V := fun i ↦ pick i (F i)
  refine ⟨F,R,?_,fun _ ↦ rfl⟩
  intro r D
  let H : Family V := fun i ↦ if _ : i < r then F i else ∅
  have he : F r = build r H := by
    unfold F
    rw [Nat.strongRec_eq]
  have hh (i : ℕ) (hi : i < r) : H i = F i := by simp [H,hi]
  rw [he]
  simp only [build, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ or_congr_right (exists_congr fun _ ↦
    merged_congr hh (fun i hi ↦ congrArg (pick i) (hh i hi)))

end Chvatal.Groups
