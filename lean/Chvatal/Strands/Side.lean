import Chvatal.Strands.Edit
import Chvatal.Strands.Chain

/-!
# Choosing which incident edge to cut at a pivot

If the pivot and the moving end lie on the same path, cut towards
the moving end. On the fixed path cut away from its fixed end.
Elsewhere either incident edge works.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {x z a b : V}

lemma cut_separates (ha : H.IsAcyclic) (he : H.Adj a b) :
    ¬ (cut H a b).Reachable a b :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha he)

lemma cut_towards (ha : H.IsAcyclic) (hn : a ≠ z) (hr : H.Reachable a z) :
    ∃ b, H.Adj a b ∧ ¬ (cut H a b).Reachable a z := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact (hn rfl).elim
  | @cons _ b _ he q =>
    have hno : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hz : (cut H a b).Reachable b z := reachable_deleteEdges_iff_exists_walk.mpr
      ⟨q, fun he ↦ hno (q.fst_mem_support_of_mem_edges he)⟩
    exact ⟨b, he, fun h ↦ cut_separates ha he (h.trans hz.symm)⟩

lemma cut_away [Finite V] (ha : H.IsAcyclic) (hr : H.Reachable a x) (ht : ¬ Tip H a) :
    ∃ b, H.Adj a b ∧ ¬ (cut H a b).Reachable b x := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  obtain ⟨b, hb, hn⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < (H.neighborSet a).ncard from lt_of_not_ge ht) p.snd
  have he : H.Adj a b := hb
  have hr' : (cut H a b).Reachable a x := reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun h ↦ hn (ha.eq_snd_of_adj_start hp he (p.snd_mem_support_of_mem_edges h))⟩
  exact ⟨b, he, fun h ↦ cut_separates ha he (hr'.trans h.symm)⟩

def forbidden (H : SimpleGraph V) (x : V) := {a | H.Reachable x a ∧ a ≠ x ∧ Tip H a}

lemma rotation_cut [Finite V] (ha : H.IsAcyclic) (sep : ¬ H.Reachable x z)
    (hx : a ≠ x) (hz : a ≠ z) (ok : a ∉ forbidden H x)
    (pos : (H.neighborSet a).Nonempty) :
    ∃ b, H.Adj a b ∧ ¬ (cut H a b).Reachable a z ∧ ¬ (cut H a b).Reachable b x := by
  by_cases hr : H.Reachable a z
  · obtain ⟨b, he, h⟩ := cut_towards ha hz hr
    exact ⟨b, he, h, fun h' ↦ sep (((h'.mono (deleteEdges_le _)).symm.trans
      he.symm.reachable).trans hr)⟩
  by_cases hr' : H.Reachable a x
  · obtain ⟨b, he, h⟩ := cut_away ha hr' (fun ht ↦ ok ⟨hr'.symm, hx, ht⟩)
    exact ⟨b, he, fun h' ↦ hr (h'.mono (deleteEdges_le _)), h⟩
  obtain ⟨b, hb⟩ := pos
  have he : H.Adj a b := hb
  exact ⟨b, he, fun h' ↦ hr (h'.mono (deleteEdges_le _)),
    fun h ↦ hr' (he.reachable.trans (h.mono (deleteEdges_le _)))⟩

end Chvatal.Strands
