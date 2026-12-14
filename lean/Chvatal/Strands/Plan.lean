import Chvatal.Strands.Activation
import Chvatal.Strands.Hall
import Chvatal.Strands.Preparing
import Chvatal.Strands.Numbers

/-!
# Preparing the strand plan

The combinatorial input is a quota cover for the specified tests.
All trees, contacts, pivot assignments, rotations and simultaneous
changes are then obtained from that cover and the two thinned lists.
-/

namespace Chvatal.Strands

open SimpleGraph LocalHall

variable {V : Type*} [Fintype V] {F G H : SimpleGraph V} {A W : Set V}
    {t M u w l q s d j : ℕ}

theorem Routing.plan (R : Routing F A W t M) (h : Limits t u M s d j w)
    (sub : F ≤ G) (apart : Disjoint A W) (hl : 1 ≤ l)
    (hq : (q : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ))
    (cover : ShortCover G A (R.tests u) l q H) :
    Nonempty (Plan G F A W l t s j ((pivotCount t)^w)) := by
  obtain ⟨D⟩ := R.allocate h.scale h.order h.logarithm h.cutoff hq h.depth sub apart cover
  let B := D.extensions.graph cover.support
  let U := D.extensions.used
  have original : Original G U B := D.extensions.original cover
  obtain ⟨T⟩ := D.trees cover
  obtain ⟨c, hc, load⟩ := R.contacts (by have := h.scale.large; omega)
  let K := R.graph ⊔ B
  have host : K ≤ G := sup_le (R.sub.trans sub) original.sub
  have size (a : V) : (MakeSwitch.ball K a (2*j+2)).ncard ≤ s^120 :=
    R.enlarged_ball h.scale original.linear h.size a
  have options (x : A) :
      ∃ P : Set V, s^8 ≤ P.ncard ∧ ∀ z ∈ P, ∃ H' L, Trace G B K x.val j z H' L := by
    obtain ⟨p⟩ := R.private_pivots ((Nat.mul_le_mul_left (d+1) (size x)).trans h.small)
      h.room (show R.graph ≤ K from le_sup_left)
    let S : Search G B K x.val A j d := ⟨p, h.many, le_sup_right, host, original.linear,
      original.acyclic, fun a ha ↦ original.positive a (.inl ha)⟩
    obtain ⟨P, hp, _, seq⟩ := S.positions x.property
    exact ⟨P, Nat.le_of_mul_le_mul_left (h.growth.trans hp) (by positivity), seq⟩
  choose P large seq using options
  have assigned (a : A) (z : P a) := seq a z z.property
  choose change touched run using assigned
  let trees : Trees G F (tips B U) (W \ U) ((pivotCount t)^w) :=
    ⟨T.tree, T.root, T.separate, T.inside, fun i ↦ (T.factor i).trans R.sub, T.many⟩
  refine ⟨U, Set.subset_union_left, ?_, B, original, fun _ ↦ D.extensions.size cover hl,
    trees, c, hc, load, K, le_sup_right, host, size, P, large, change, touched, run⟩
  rintro a (ha | ⟨i, rfl⟩)
  · exact .inl ha
  · exact .inr (D.extensions.targets i)

end Chvatal.Strands
