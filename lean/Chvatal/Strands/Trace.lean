import Chvatal.Strands.Rotation
import Chvatal.MakeSwitch.Volume

/-!
# Recording the edges of an activation

The initial cut touches two vertices. Each rotation adds at most the
pivot and the next position to the touched vertices, since the current
position has already been touched. The resulting bound is stronger than
counting both ends of each edge change separately.
-/

namespace Chvatal.Strands

open SimpleGraph MakeSwitch

variable {V : Type*} {G B H K : SimpleGraph V} {x y z a b : V} {T : Set V} {i j : ℕ}

/-- The auxiliary graph K contains the original strand edges and every
edge offered as a pivot. -/
inductive Trace (G B K : SimpleGraph V) (x : V) :
    ℕ → V → SimpleGraph V → Set V → Prop
  | start {y : V} (e : B.Adj x y) (s : Two G B x y (cut B x y)) :
      Trace G B K x 0 y (cut B x y) {x,y}
  | step {i : ℕ} {z : V} {H : SimpleGraph V} {T : Set V} {a b : V}
      (prev : Trace G B K x i z H T)
      (pivot : K.Adj z a) (old : B.Adj a b) (fresh : a ∉ T)
      (s : Two G B x b (cut H a b ⊔ edge a z)) :
      Trace G B K x (i+1) b (cut H a b ⊔ edge a z) (insert a (insert b T))

namespace Trace

variable (p : Trace G B K x i z H T)
include p

lemma state : Two G B x z H := by cases p <;> assumption

lemma fixed : x ∈ T := by
  induction p with
  | start => exact .inl rfl
  | step _ _ _ _ _ ih => exact .inr (.inr ih)

lemma moving : z ∈ T := by
  cases p with
  | start => exact .inr rfl
  | step => exact .inr (.inl rfl)

lemma small [Finite V] : T.ncard ≤ 2*i+2 := by
  induction p with
  | start e => rw [Set.ncard_pair e.ne]
  | @step i z H T a b _ _ _ _ _ ih =>
    have := Set.ncard_insert_le a (insert b T)
    have := Set.ncard_insert_le b T
    omega

lemma original (hu : a ∉ T) : H.neighborSet a = B.neighborSet a := by
  induction p with
  | start =>
    exact cut_neighbors B (fun he ↦ hu (.inl he)) (fun he ↦ hu (.inr he))
  | @step i z H T w b prev _ _ _ _ ih =>
    have h₁ : a ≠ w := fun he ↦ hu (.inl he)
    have h₂ : a ≠ b := fun he ↦ hu (.inr (.inl he))
    have h₃ : a ∉ T := fun h ↦ hu (.inr (.inr h))
    have h₄ : a ≠ z := fun he ↦ h₃ (he.symm ▸ prev.moving)
    rw [add_neighbors _ h₁ h₄, cut_neighbors _ h₁ h₂, ih h₃]

lemma nearby (sub : B ≤ K) : T ⊆ MakeSwitch.ball K x (2*i+1) := by
  induction p with
  | start e =>
    rintro u (rfl | rfl)
    · exact center_mem ..
    · exact ⟨(sub e).toWalk, by simp⟩
  | @step i z H T a b prev ea eb _ _ ih =>
    obtain ⟨w, hw⟩ := ih prev.moving
    rintro u (rfl | rfl | hu)
    · exact ⟨w.concat ea, by rw [Walk.length_concat]; omega⟩
    · exact ⟨(w.concat ea).concat (sub eb), by rw [Walk.length_concat, Walk.length_concat]; omega⟩
    · obtain ⟨q, hq⟩ := ih hu
      exact ⟨q, by omega⟩

lemma inside {U : Set V} (sub : ∀ a b, B.Adj a b → a ∈ U) : T ⊆ U := by
  induction p with
  | start e =>
    rintro u (rfl | rfl)
    · exact sub _ _ e
    · exact sub _ _ e.symm
  | step _ _ e _ _ ih =>
    rintro u (rfl | rfl | hu)
    · exact sub _ _ e
    · exact sub _ _ e.symm
    · exact ih hu

end Trace

end Chvatal.Strands
