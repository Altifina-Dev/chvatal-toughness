import Chvatal.Access.Parity

/-!
# Pairing an even set of leaves in a connected subcubic graph

The parity subgraph has maximum degree two. A path between two of its
odd vertices uses every incident edge at each vertex it visits. Removing
it therefore leaves the other paths vertex-disjoint from this one.
-/

namespace Chvatal.Access

open SimpleGraph MakeSwitch

variable {V : Type*} {G H : SimpleGraph V} {D : Set V} {x y : V}

def pairedEnds (Q : Set (SwitchPath G)) : Set V :=
  {z | ∃ p ∈ Q, z ∈ p.ends}

structure Pairs (Q : Set (SwitchPath G)) (D : Set V) : Prop where
  finite : Q.Finite
  disjoint : Q.Pairwise fun p q ↦ Disjoint p.vertices q.vertices
  ends : pairedEnds Q = D

variable [Finite V]

lemma other_odd (hb : Boundary H D) (hx : x ∈ D) :
    ∃ y ∈ D, x ≠ y ∧ H.Reachable x y := by
  classical
  let := Fintype.ofFinite V
  let C := {y | H.Reachable x y}
  let K := withinSet H C
  have he (v) (hv : v ∈ C) : K.neighborSet v = H.neighborSet v := by
    ext z
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hv, Reachable.trans hv (Adj.reachable h)⟩⟩
  have odd : Odd (K.degree x) := by
    rw [← ncard_neighborSet, he x Reachable.rfl, Nat.odd_iff]
    exact (hb x).mpr hx
  obtain ⟨y, hn, ho⟩ := K.exists_ne_odd_degree_of_exists_odd_degree x odd
  rw [← ncard_neighborSet, Nat.odd_iff] at ho
  have hy : y ∈ C := by
    have hp : 0 < (K.neighborSet y).ncard := by omega
    obtain ⟨_, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
    exact hz.2.1
  rw [he y hy] at ho
  exact ⟨y, (hb y).mp ho, hn.symm, hy⟩

omit [Finite V] in
lemma path_in (h : H ≤ G) (hne : x ≠ y) (hr : H.Reachable x y) :
    ∃ p : SwitchPath G, p.src = x ∧ p.dst = y ∧ p.graph ≤ H := by
  obtain ⟨w, hw⟩ := hr.exists_isPath
  let q : SwitchPath H := ⟨x, y, w, hw, hne⟩
  obtain ⟨p, hx, hy, he⟩ := SwitchPath.promote h q
  exact ⟨p, hx, hy, he.le.trans w.toSubgraph.spanningCoe_le⟩

lemma degree_remove (p : SwitchPath G) (hp : p.graph ≤ H) (z : V) :
    ((H \ p.graph).neighborSet z).ncard + (p.graph.neighborSet z).ncard =
      (H.neighborSet z).ncard := by
  rw [neighborSet_sdiff]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ hp h)

lemma decompose (H : SimpleGraph V) (sub : H ≤ G) (D : Set V)
    (hb : Boundary H D) (deg : ∀ z, (H.neighborSet z).ncard ≤ 2) :
    ∃ Q : Set (SwitchPath G), Pairs Q D ∧ ∀ p ∈ Q, p.graph ≤ H := by
  rcases D.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst D
    exact ⟨∅, ⟨Set.finite_empty, by simp, by simp [pairedEnds]⟩, by simp⟩
  obtain ⟨y, hy, hne, hr⟩ := other_odd hb hx
  obtain ⟨p, h₁, h₂, hp⟩ := path_in sub hne hr
  have ends : p.ends = {x, y} := by ext; simp [SwitchPath.ends, h₁, h₂]
  have subD : p.ends ⊆ D := by
    rw [ends]; exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have he := remove_pair hx hy hne
  let K := H \ p.graph
  have hK : K ≤ H := sdiff_le
  have hd (z) : (K.neighborSet z).ncard ≤ 2 :=
    (Set.ncard_le_ncard (show K.neighborSet z ⊆ H.neighborSet z from fun _ h ↦ hK h)).trans (deg z)
  have hz (z) (hv : z ∈ p.vertices) : (K.neighborSet z).ncard = 0 := by
    have hh := degree_remove p hp z
    have hm := deg z
    change ((H \ p.graph).neighborSet z).ncard = 0
    by_cases h : z ∈ p.ends
    · have h' := (hb z).mpr (subD h)
      rw [p.degree_end h] at hh
      omega
    · rw [p.degree_internal hv h] at hh
      omega
  have hb' : Boundary K (D \ {x, y}) := by
    intro z
    rw [← ends]
    by_cases h : z ∈ p.ends
    · rw [hz z (p.ends_subset h)]; simp [h]
    have hn : (p.graph.neighborSet z).ncard % 2 ≠ 1 := mt (p.odd_iff z).mp h
    have ht := degree_remove p hp z
    rw [Set.mem_sdiff, and_iff_left h, ← hb z]
    unfold K
    omega
  obtain ⟨Q, hQ, subQ⟩ := decompose K (hK.trans sub) (D \ {x, y}) hb' hd
  have sep (q) (hq : q ∈ Q) : Disjoint p.vertices q.vertices := by
    refine Set.disjoint_left.mpr fun z hv hw ↦ ?_
    have hs : q.graph.neighborSet z ⊆ K.neighborSet z := fun _ h ↦ subQ q hq h
    exact (q.degree_pos hw).not_ge ((Set.ncard_le_ncard hs).trans_eq (hz z hv))
  refine ⟨insert p Q, ⟨hQ.finite.insert _, ?_, ?_⟩, ?_⟩
  · rintro a (rfl | ha) b (rfl | hb) hn
    · exact (hn rfl).elim
    · exact sep _ hb
    · exact (sep _ ha).symm
    · exact hQ.disjoint ha hb hn
  · have hu : pairedEnds (insert p Q) = p.ends ∪ pairedEnds Q := by
      ext z
      constructor
      · rintro ⟨q, hq, hw⟩
        rcases hq with rfl | hq
        · exact .inl hw
        · exact .inr ⟨q, hq, hw⟩
      · rintro (hz | ⟨q, hq, hz⟩)
        · exact ⟨p, Set.mem_insert _ _, hz⟩
        · exact ⟨q, .inr hq, hz⟩
    rw [hu, hQ.ends, ← ends, Set.union_sdiff_cancel subD]
  · rintro q (rfl | hq)
    · exact hp
    · exact (subQ _ hq).trans hK
termination_by D.ncard

/-- Pair D by vertex-disjoint paths, expressed in the ambient graph. -/
theorem pair_leaves (sub : H ≤ G) (D : Set V) (even : Even D.ncard)
    (connected : ∀ x ∈ D, ∀ y ∈ D, H.Reachable x y)
    (deg : ∀ z, (H.neighborSet z).ncard ≤ 3) (leaves : ∀ x ∈ D, (H.neighborSet x).ncard ≤ 1) :
    ∃ Q : Set (SwitchPath G), Pairs Q D ∧ ∀ p ∈ Q, p.graph ≤ H := by
  obtain ⟨K, hK, hb⟩ := parity_graph H D even connected
  have hd (z) : (K.neighborSet z).ncard ≤ 2 := by
    have h := Set.ncard_le_ncard (show K.neighborSet z ⊆ H.neighborSet z from fun _ h ↦ hK h)
    by_cases hz : z ∈ D
    · exact (h.trans (leaves _ hz)).trans (by decide)
    have h₁ := h.trans (deg z)
    have h₂ := mt (hb z).mp hz
    omega
  obtain ⟨Q, hQ, hs⟩ := decompose K (hK.trans sub) D hb hd
  exact ⟨Q, hQ, fun p hp ↦ (hs p hp).trans hK⟩

end Chvatal.Access
