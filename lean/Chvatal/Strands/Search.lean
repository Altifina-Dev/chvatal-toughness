import Chvatal.Strands.Trace
import Chvatal.Strands.Counting

/-!
# One layer of private pivots

Each current position keeps its own sequence of rotations. A pivot of
a previous layer cannot be offered again. This lets us evaluate every
candidate using its original neighbor set.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {G B K H : SimpleGraph V} {x z : V} {i j d : ℕ} {R L T A : Set V}

structure Search (G B K : SimpleGraph V) (x : V) (A : Set V) (j d : ℕ) where
  pivots : Private K (MakeSwitch.ball K x (2*j+2)) A d
  many : 16 ≤ d
  sub : B ≤ K
  host : K ≤ G
  linear : Linear B
  acyclic : B.IsAcyclic
  positive : ∀ a ∈ A, (B.neighborSet a).Nonempty

namespace Search

variable (S : Search G B K x A j d)

def accounted (R : Set V) (z : V) (T : Set V) :=
  ∀ a ∈ T, a = x ∨ a = z ∨ a ∈ R ∨
    ∃ p : MakeSwitch.ball K x (2*j+2) × Fin d, p.1.val ∈ R ∧ S.pivots.child p = a

def witness (i : ℕ) (R : Set V) (z : V) :=
  ∃ H T, Trace G B K x i z H T ∧ S.accounted R z T

structure Layer (i : ℕ) (R L : Set V) : Prop where
  nonempty : L.Nonempty
  disjoint : Disjoint R L
  small : R.ncard ≤ L.ncard
  large : d^i ≤ 4^i * L.ncard
  seq : ∀ z ∈ L, S.witness i R z

variable {S}

lemma Layer.locality (h : S.Layer i R L) (hi : i ≤ j) :
    L ⊆ MakeSwitch.ball K x (2*j+2) := by
  intro z hz
  obtain ⟨_, _, ht, _⟩ := h.seq z hz
  obtain ⟨p, hp⟩ := ht.nearby S.sub ht.moving
  exact ⟨p, by omega⟩

lemma advance [Finite V] (S : Search G B K x A j d)
    (trace : Trace G B K x i z H T) (track : S.accounted R z T)
    (hz : z ∈ L) (hn : z ∉ R) (u : MakeSwitch.ball K x (2*j+2) × Fin d)
    (src : u.1.val = z) (ok : S.pivots.child u ∉ insert x (R ∪ L))
    (end_ok : S.pivots.child u ∉ forbidden H x) :
    ∃ b, B.Adj (S.pivots.child u) b ∧ S.witness (i+1) (R ∪ L) b := by
  let a := S.pivots.child u
  have fresh : a ∉ T := by
    intro ht
    rcases track a ht with he | he | hr | ⟨w, hw, eq⟩
    · exact ok (.inl he)
    · exact ok (.inr (.inr (show a ∈ L from he.symm ▸ hz)))
    · exact ok (.inr (.inl hr))
    · obtain rfl := S.pivots.child.injective eq
      exact hn (src ▸ hw)
  have he : K.Adj z a := src ▸ S.pivots.adj u
  obtain ⟨b, hb, hs⟩ := trace.state.step (S.host he.symm)
    (fun h ↦ ok (.inl h)) end_ok (S.positive _ (S.pivots.target u)) (trace.original fresh)
  refine ⟨b, hb, _, _, trace.step he hb fresh hs, ?_⟩
  rintro v (rfl | rfl | hv)
  · exact .inr (.inr (.inr ⟨u, .inr (src.symm ▸ hz), rfl⟩))
  · exact .inr (.inl rfl)
  · rcases track v hv with e | e | h | ⟨w, hw, he⟩
    · exact .inl e
    · exact .inr (.inr (.inl (.inr (e.symm ▸ hz))))
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr ⟨w, .inl hw, he⟩))

end Search

end Chvatal.Strands
