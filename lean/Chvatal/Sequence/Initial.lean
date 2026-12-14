import Chvatal.Modules.Cover
import Chvatal.Sequence.Project
import Chvatal.Strands.Chain
import Chvatal.Strands.Edit

/-!
# The forest before the first block

Take the union of the paths through the vertices outside the blocks.
Every edge belongs to a component with a tip. In a graph of maximum
degree two this rules out a cycle, since deleting a nonbridge would
leave two new tips in the component of an old tip.
-/

namespace Chvatal.Sequence

open SimpleGraph SwitchPath Strands
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {x y : V}

private lemma positive_of_reaches [Finite V] (h : H.Reachable x y) (hn : x ≠ y) :
    0 < (H.neighborSet x).ncard := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hn rfl).elim
  | cons e _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,e⟩

lemma acyclic_of_tips [Finite V] (hd : Linear H)
    (ht : ∀ x y, H.Adj x y → ∃ z, Tip H z ∧ H.Reachable x z) : H.IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  intro x y he
  apply isBridge_iff.mpr
  intro hr
  let K := cut H x y
  change K.Reachable x y at hr
  have hc : K ≤ H := deleteEdges_le _
  have hk : Linear K := fun v => (Set.ncard_le_ncard (fun _ h => hc h)).trans (hd v)
  have he' (a b) (e : H.Adj a b) : K.Reachable a b := by
    by_cases h : s(a,b) = s(x,y)
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr
      · exact hr.symm
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨e,h⟩)
  obtain ⟨z,hz,hxz⟩ := ht x y he
  have hreach : K.Reachable x z := by
    clear hz
    rw [reachable_iff_reflTransGen] at hxz
    induction hxz with
    | refl => exact .rfl
    | tail _ e ih => exact ih.trans (he' _ _ e)
  have hx : (K.neighborSet x).ncard + 1 = (H.neighborSet x).ncard := by
    simpa only [hit_self,hit_zero he.ne,add_zero] using cut_degree he x
  have hy : (K.neighborSet y).ncard + 1 = (H.neighborSet y).ncard := by
    simpa only [hit_self,hit_zero he.ne.symm,zero_add] using cut_degree he y
  have hxt : Tip K x := by unfold Tip; have := hd x; omega
  have hyt : Tip K y := by unfold Tip; have := hd y; omega
  have hzt : Tip K z := (Set.ncard_le_ncard (fun _ h => hc h)).trans hz
  rcases hk.tips hxt hyt hzt he.ne hr hreach with rfl | rfl
  · have := positive_of_reaches hr he.ne
    unfold Tip at hz
    omega
  · have := positive_of_reaches hr.symm he.ne.symm
    unfold Tip at hz
    omega

theorem initial [Fintype V] {R Y : Set V} {Q : Set (SwitchPath G)}
    (h : Modules.Cover G (R \ Y) (Access.pairedEnds Q) Q) (hy : Y ⊆ R)
    (he : Access.pairedEnds Q ⊆ Y) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧ Strands.Linear H ∧ Within H R ∧
      (∀ x ∈ R \ Y, (H.neighborSet x).ncard = 2) ∧
      (∀ x ∈ Y, (H.neighborSet x).ncard = if x ∈ Access.pairedEnds Q then 1 else 0) := by
  let P : ↥Q → SwitchPath G := Subtype.val
  let H := unionGraph P
  have sep : Separated P := fun i j hij =>
    h.paired.disjoint i.property j.property (fun e => hij (Subtype.ext e))
  have hl : Linear H := by
    intro x
    by_cases hu : ∃ i, x ∈ (P i).vertices
    · by_cases hv : ∃ i, x ∈ (P i).ends
      · exact (sep.degree_end hv).trans_le (by decide)
      · exact (sep.degree_internal hu hv).le
    · exact (degree_outside hu).trans_le (Nat.zero_le _)
  have ha : H.IsAcyclic := by
    refine acyclic_of_tips hl ?_
    intro x y e
    obtain ⟨i,hi⟩ := iSup_adj.mp e
    have hs : (P i).src ∈ (P i).ends := .inl rfl
    exact ⟨(P i).src,(sep.degree_end ⟨i,hs⟩).le,
      (P i).reaches (le_unionGraph P i) ((P i).vertex_of_adj hi) ((P i).ends_subset hs)⟩
  refine ⟨H, unionGraph_le P, ha, hl, ?_, ?_, ?_⟩
  · intro x y e
    obtain ⟨i,hi⟩ := iSup_adj.mp e
    by_cases hx : x ∈ (P i).ends
    · exact hy (he ⟨_,i.property,hx⟩)
    · exact ((h.internal x).mp ⟨_,i.property,(P i).vertex_of_adj hi,hx⟩).1
  · intro x hx
    obtain ⟨p,hp,hx',_⟩ := (h.internal x).mpr hx
    refine sep.degree_internal ⟨⟨p,hp⟩,hx'⟩ ?_
    rintro ⟨i,hi⟩
    exact hx.2 (he ⟨_,i.property,hi⟩)
  · intro x hx
    split
    · next hu =>
      obtain ⟨p,hp,he⟩ := hu
      exact sep.degree_end ⟨⟨p,hp⟩,he⟩
    · next hu =>
      apply degree_outside (P := P)
      rintro ⟨i,hi⟩
      exact ((h.internal x).mp ⟨_,i.property,hi,fun he => hu ⟨_,i.property,he⟩⟩).2 hx

end Chvatal.Sequence
