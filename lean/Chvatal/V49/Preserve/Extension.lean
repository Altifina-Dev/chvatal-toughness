import Chvatal.Access.Extend

/-!
# Keeping the edges during extension at both roots

Use the same concatenation as in the completion theorem. In addition
to its support and ends, keep track of the entire middle path.
-/

namespace Chvatal.Access.Prepared

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V} {x : V}
    {M : Prepared G r E} {L : Set (SwitchPath G)} {p q : SwitchPath G} {i j : I}

namespace Completion

theorem extend_preserving (h : M.Completion L) (hp : p ∈ L) :
    ∃ q, M.Extension p q ∧ p.graph ≤ q.graph := by
  obtain ⟨i, j, hi, hj, hn⟩ := h.endpoints hp
  let w := p.walk.copy hi hj
  let l := (M.item i).access.reverse
  let t := (M.item j).access
  have hw : w.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact p.simple.support_nodup
  have left (z) : z ∈ l.support ↔ z ∈ (M.item i).access.support := by simp [l]
  have middle (z) : z ∈ w.support ↔ z ∈ p.vertices := by rw [Walk.support_copy]; rfl
  have hlw := MakeSwitch.append_path (M.item i).simple.reverse hw
    (fun z hz hz' ↦ (h.at_root hp ((middle z).mp hz')
      (.inr ((left z).mp hz) : z ∈ (M.item i).vertices)).1)
  have simple : ((l.append w).append t).IsPath := by
    refine MakeSwitch.append_path hlw (M.item j).simple ?_
    intro z hz hz'
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact (Set.disjoint_left.mp (M.apart hn) (.inr ((left z).mp hz)) (.inr hz')).elim
    · exact (h.at_root hp ((middle z).mp hz) (.inr hz' : z ∈ (M.item j).vertices)).1
  have diff : (M.item i).switch.a ≠ (M.item j).switch.a := by
    intro he
    exact hn (M.unique (M.switch_mem i) (he.symm ▸ M.switch_mem j))
  let q : SwitchPath G := ⟨_, _, _, simple, diff⟩
  have eq (k) : r k ∈ p.ends ↔ k = i ∨ k = j := by
    have inj : Function.Injective r := fun a b he ↦ M.unique (M.item a).start_mem
      ((congrArg (fun z ↦ z ∈ (M.item b).vertices) he).mpr (M.item b).start_mem)
    simp [SwitchPath.ends, hi, hj, inj.eq_iff]
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · have pos (k) : (M.item k).access.length ≠ 0 :=
      fun h₀ ↦ M.access_free k (Walk.eq_of_length_eq_zero h₀)
    change 2 ≤ ((l.append w).append t).length
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
    unfold t
    have := pos i
    have := pos j
    omega
  · intro z
    change z = (M.item i).switch.a ∨ z = (M.item j).switch.a ↔ _
    simp only [eq]
    constructor
    · rintro (he | he)
      · exact ⟨i, .inl rfl, he⟩
      · exact ⟨j, .inr rfl, he⟩
    · rintro ⟨k, rfl | rfl, he⟩
      · exact .inl he
      · exact .inr he
  · intro z
    change z ∈ ((l.append w).append t).support ↔ _
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, left, middle]
    simp only [eq]
    constructor
    · rintro ((hz | hz) | hz)
      · exact .inr ⟨i, .inl rfl, hz⟩
      · exact .inl hz
      · exact .inr ⟨j, .inr rfl, hz⟩
    · rintro (hz | ⟨k, rfl | rfl, hz⟩)
      · exact .inl (.inr hz)
      · exact .inl (.inl hz)
      · exact .inr hz
  · intro x y he
    change ((l.append w).append t).toSubgraph.Adj x y
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_append, Walk.edges_append,
      Walk.edges_copy, List.mem_append, List.mem_append]
    exact .inl (.inr (Walk.adj_toSubgraph_iff_mem_edges.mp he))

end Completion

end Chvatal.Access.Prepared
