import Chvatal.Covers.Witness
import Chvatal.Covers.Towards
import Chvatal.Covers.Double

/-! # A legal continuation for each available pivot -/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] {T : Setup V} {G H : SimpleGraph V}
    {U : Set V} {r p x y : V}

omit [Fintype V] in
lemma unchanged_at (h : Change T G H r p U) (hx : x ∉ zone G 1 U) :
    ¬ H.Adj x p := by
  intro e
  exact hx ⟨p,h.last,near_adj ((h.edit.adj hx).mpr e)⟩

lemma Change.pivot (h : Change T G H r p U) (D : Direction G)
    (hb : Best T G) (hr : deg G r < T.demand r)
    (ha : 1 ≤ T.radius) (hx : x ∉ zone G 1 U)
    (hd : T.demand x = 2) (e : T.graph.Adj p x) :
    ∃ z, G.Adj x z ∧ ¬ Near (cut H x z) T.radius x p ∧
      (Remote G T.radius z U → x ∈ full G ∧ D.next x = z) := by
  obtain ⟨hH,hp⟩ := h.current hb hr
  have hn := unchanged_at h hx
  have hf (hh : ¬ Near H T.radius x p) : x ∈ full G := by
    have hl := hH.fits x
    have h' : ¬ deg H x < T.demand x := fun ht ↦ hh (hH.blocked ha ht hp e.symm)
    change (G.neighborSet x).ncard = 2
    rw [h.edit x hx]
    exact (le_antisymm hl (le_of_not_gt h')).trans hd
  by_cases hh : Near H T.radius x p
  · have hh' : Tip H p := Nat.le_of_lt_succ (hp.trans_le (T.bound p))
    obtain ⟨z,hz,hcut⟩ := towards hH.linear hh' e.ne.symm hn hh.1
    have hg := (h.edit.adj hx).mpr hz
    refine ⟨z,hg,fun h ↦ hcut h.1,fun hfar ↦ ?_⟩
    exfalso
    have hsep : ∀ w ∈ zone G 1 U, ¬ Near G T.radius x w := by
      rintro w ⟨v,hv,hw⟩ hn'
      exact hfar v hv ((((near_adj hg.symm).trans hn').trans hw).mono (by omega))
    exact hfar p h.last (((near_adj hg.symm).trans (h.edit.pull hsep hh)).mono (by omega))
  · exact ⟨D.next x,D.edge x (hf hh),fun he ↦ hh (he.sub (deleteEdges_le _)),
      fun _ ↦ ⟨hf hh,rfl⟩⟩

lemma Change.rotate (h : Change T G H r p U) (ha : 1 ≤ T.radius)
    (hx : x ∉ zone G 1 U) (hf : T.fixed.neighborSet x = ∅)
    (e : T.graph.Adj p x) (hg : G.Adj x y)
    (hn : ¬ Near (cut H x y) T.radius x p) :
    Change T G (cut H x y ⊔ edge x p) r y (insert y U) := by
  let X := zone G 1 (insert y U)
  have he : x ∈ X := ⟨y,Set.mem_insert _ _,near_adj hg⟩
  have hh : zone G 1 U ⊆ X := zone_mono _ _ (Set.subset_insert _ _)
  have hy : y ∈ X := zone_self _ _ _ (Set.mem_insert _ _)
  have hp := hh (zone_self _ _ _ h.last)
  refine ⟨Set.mem_insert_of_mem _ h.start,Set.mem_insert _ _,
    (h.legal.cut_at hf y).join e.symm hn,?_,?_⟩
  · intro v hv
    exact (h.edit v (fun hv' ↦ hv (hh hv'))).trans
      (((edit_cut H x y he hy) v hv).trans ((edit_join _ x p he hp) v hv))
  · intro v
    have hc := cut_degree ((h.edit.adj hx).mp hg) v
    have hd := add_degree e.ne.symm (fun he ↦ hn ((near_adj he).mono ha)) v
    have hs := h.shift v
    unfold deg at hs ⊢
    omega

end Chvatal.Covers
