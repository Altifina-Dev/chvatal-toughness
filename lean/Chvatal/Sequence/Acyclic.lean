import Chvatal.Sequence.Project
import Chvatal.Strands.Edit

/-!
# Restoring the compressed paths

Insert the new edges one at a time. If an edge closed a cycle, the
other part of this cycle would project to a connection already present
between its endpoints in the smaller forest.
-/

namespace Chvatal.Sequence

open SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Finite V] {H P L : SimpleGraph V} {Y : Set V}

theorem Compress.restore (h : Compress H P Y) (ha : H.IsAcyclic)
    (hl : Within L Y) (hd : ∀ ⦃x y⦄, L.Adj x y → ¬ P.Adj x y)
    (hw : (P ⊔ L).IsAcyclic) : (H ⊔ L).IsAcyclic := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    by_cases hn : L = ⊥
    · simpa [hn] using ha
    rw [eq_bot_iff_forall_not_adj] at hn
    push Not at hn
    obtain ⟨x,y,e⟩ := hn
    let B := cut L x y
    have hsub : B ≤ L := deleteEdges_le _
    have hb : ¬ B.Adj x y := fun he ↦ (deleteEdges_adj.mp he).2 rfl
    have hs : B < L := lt_of_le_not_ge hsub (fun h ↦ hb (h e))
    have ht : Within B Y := fun _ _ he ↦ hl (hsub he)
    have hle : P ⊔ B ≤ P ⊔ L := sup_le_sup_left hsub _
    have hh := ih B hs ht (fun _ _ he ↦ hd (hsub he)) (hw.anti hle)
    have hf : ¬ (H ⊔ B).Reachable x y := by
      intro hr
      have hp := h.project ht (hl e) (hl e.symm) hr
      have hdel : P ⊔ B ≤ cut (P ⊔ L) x y := by
        intro u v huv
        apply deleteEdges_adj.mpr
        refine ⟨hle huv,?_⟩
        intro he
        have hn : ¬ (P ⊔ B).Adj x y := fun h ↦ h.elim (hd e) hb
        rcases Sym2.eq_iff.mp (show s(u,v) = s(x,y) from he) with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hn huv
        · exact hn huv.symm
      have he : (P ⊔ L).Adj x y := Or.inr e
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hw he) (hp.mono hdel)
    have he : B ⊔ edge x y = L :=
      sdiff_sup_cancel ((edge_le_iff L).mpr (Or.inr e))
    simpa only [sup_assoc,he] using hh.sup_edge_of_not_reachable hf

end Chvatal.Sequence
