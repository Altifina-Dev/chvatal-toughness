import Chvatal.Strands.Input
import Chvatal.MakeSwitch.Volume

/-!
# Growing disjoint trees by private neighbors

Each child has only one possible parent and no child can be a root.
Consequently the root and depth of every generated vertex are unique.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {K : SimpleGraph V} {D W R : Set V} {p w : ℕ}

structure Branching (K : SimpleGraph V) (D W R : Set V) (p w : ℕ) where
  assignment : Private K D W p
  separate : Disjoint R W
  parents : ∀ r ∈ R, MakeSwitch.ball K r w ⊆ D

namespace Branching

variable (B : Branching K D W R p w)

inductive Level (r : R) : ℕ → V → Prop
  | root : Level r 0 r.val
  | grow {i : ℕ} {u : V} (old : Level r i u) (hu : u ∈ D) (k : Fin p) :
      Level r (i+1) (B.assignment.child (⟨u, hu⟩, k))

variable {B} {r s : R} {i j : ℕ} {u v : V}

lemma Level.next (h : B.Level r (i+1) v) : v ∈ W := by
  cases h with
  | grow => exact B.assignment.target _

lemma Level.zero (h : B.Level r 0 u) : u = r.val := by cases h; rfl

lemma Level.unique (h : B.Level r i u) (g : B.Level s j u) : r = s ∧ i = j := by
  induction h generalizing j with
  | root =>
    cases j with
    | zero => exact ⟨Subtype.ext g.zero, rfl⟩
    | succ => exact (Set.disjoint_left.mp B.separate r.property g.next).elim
  | @grow i u old hu k ih =>
    cases j with
    | zero =>
      have hm := B.assignment.target (⟨u, hu⟩, k)
      exact (Set.disjoint_left.mp B.separate s.property (g.zero ▸ hm)).elim
    | succ j =>
      have inv {v} (h : B.Level s (j+1) v) :
          ∃ (y : D) (m : Fin p), B.Level s j y.val ∧ B.assignment.child (y, m) = v := by
        cases h with
        | grow h hv m => exact ⟨⟨_, hv⟩, m, h, rfl⟩
      obtain ⟨y, m, hy, he⟩ := inv g
      obtain ⟨h₁, _⟩ := Prod.mk.inj (B.assignment.child.injective he)
      have heq : y.val = u := congrArg Subtype.val h₁
      have hh := ih (show B.Level s j u from heq ▸ hy)
      exact ⟨hh.1, congrArg Nat.succ hh.2⟩

lemma Level.distance (h : B.Level r i u) : u ∈ MakeSwitch.ball K r.val i := by
  induction h with
  | root => exact MakeSwitch.center_mem ..
  | @grow i u old hu k ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q.concat (B.assignment.adj (⟨u, hu⟩, k)), by rw [Walk.length_concat]; omega⟩

lemma Level.parent (h : B.Level r i u) (hi : i ≤ w) : u ∈ D := by
  obtain ⟨q, hq⟩ := h.distance
  exact B.parents r r.property ⟨q, hq.trans hi⟩

lemma size [Finite V] (B : Branching K D W R p w) (r : R) (hi : i ≤ w) :
    p^i ≤ {u | B.Level r i u}.ncard := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨r.val, .root⟩
  | succ i ih =>
    let L := {u | B.Level r i u}
    let f (z : L × Fin p) := B.assignment.child
      (⟨z.1.val, Level.parent z.1.property (by omega)⟩, z.2)
    have inj : Function.Injective f := by
      intro a b he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (B.assignment.child.injective he)
      exact Prod.ext (Subtype.ext (congrArg (fun u : D ↦ u.val) h₁)) h₂
    have hs : Set.range f ⊆ {u | B.Level r (i+1) u} := by
      rintro _ ⟨z, rfl⟩
      exact Level.grow z.1.property _ _
    refine le_trans ?_ (Set.ncard_le_ncard hs)
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_fin, pow_succ]
    exact Nat.mul_le_mul_right p (ih (by omega))

end Branching

end Chvatal.Strands
