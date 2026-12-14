import Chvatal.Strands.Side

/-!
# A single rotation with two new ends

A state records the degree at every vertex relative to the original
linear forest. The two missing incidences are on different components.
Cutting first and then adding the pivot edge preserves this property.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {G B H : SimpleGraph V} {x y z a b : V}

structure Two (G B : SimpleGraph V) (x z : V) (H : SimpleGraph V) : Prop where
  sub : H ≤ G
  acyclic : H.IsAcyclic
  degree : ∀ u, (H.neighborSet u).ncard + (hit u x + hit u z) = (B.neighborSet u).ncard
  apart : ¬ H.Reachable x z

namespace Two

lemma ne (s : Two G B x z H) : x ≠ z := fun eq ↦ s.apart (eq ▸ Reachable.rfl)

lemma linear (s : Two G B x z H) (h : Linear B) : Linear H := by
  intro u
  have := s.degree u
  have := h u
  omega

lemma restricted (s : Two G B x z H) (h : Linear B) : Tip H x ∧ Tip H z := by
  have hx := s.degree x
  have hz := s.degree z
  rw [hit_self] at hx hz
  have := h x
  have := h z
  unfold Tip
  omega

lemma few [Finite V] (s : Two G B x z H) (h : Linear B) :
    (forbidden H x).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr ((s.linear h).other (s.restricted h).1)

lemma start [Finite V] (sub : B ≤ G) (ha : B.IsAcyclic) (he : B.Adj x y) :
    Two G B x y (cut B x y) :=
  ⟨le_trans (deleteEdges_le _) sub, ha.anti (deleteEdges_le _),
    cut_degree he, cut_separates ha he⟩

lemma rotate [Finite V] (s : Two G B x z H) (ea : G.Adj a z) (he : H.Adj a b)
    (hz : ¬ (cut H a b).Reachable a z) (hx : ¬ (cut H a b).Reachable b x) :
    Two G B x b (cut H a b ⊔ edge a z) := by
  have hab := cut_separates s.acyclic he
  have hb : ¬ (cut H a b).Reachable b a := fun h ↦ hab h.symm
  have cutSub : cut H a b ≤ H := deleteEdges_le _
  refine ⟨sup_le (cutSub.trans s.sub) ((edge_le_iff G).mpr (.inr ea)),
    (s.acyclic.anti cutSub).sup_edge_of_not_reachable hz, ?_, ?_⟩
  · intro u
    rw [add_degree ea.ne (fun e ↦ hz e.reachable)]
    have := cut_degree he u
    have := s.degree u
    omega
  · intro hr
    by_cases h : (cut H a b).Reachable b z
    · have h₁ : ¬ H.Reachable x a := fun e ↦
        s.apart ((e.trans he.reachable).trans (h.mono cutSub))
      have h₂ := not_touched (cut H a b) (fun ha ↦ h₁ (ha.mono cutSub))
        (fun hz ↦ s.apart (hz.mono cutSub)) hr
      exact hx h₂.symm
    · exact hx (not_touched _ hb h hr.symm)

lemma step [Finite V] (s : Two G B x z H) (ea : G.Adj a z) (hn : a ≠ x)
    (ok : a ∉ forbidden H x) (pos : (B.neighborSet a).Nonempty)
    (fresh : H.neighborSet a = B.neighborSet a) :
    ∃ b, B.Adj a b ∧ Two G B x b (cut H a b ⊔ edge a z) := by
  obtain ⟨b, he, hz, hx⟩ := rotation_cut s.acyclic s.apart hn ea.ne ok (fresh.symm ▸ pos)
  exact ⟨b, (show b ∈ B.neighborSet a from fresh ▸ (show b ∈ H.neighborSet a from he)),
    s.rotate ea he hz hx⟩

end Two

end Chvatal.Strands
