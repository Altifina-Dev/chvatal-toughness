import Chvatal.Covers.Pivot
import Chvatal.Rotations.Arena

/-! # Offering an original neighbor of each pivot -/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] {T : Setup V} {G : SimpleGraph V}
    {D : Direction G} {R U Z : Set V} {p x : V} {i : ℕ}

lemma Witness.extend (h : Best T G) (ha : 1 ≤ T.radius)
    (ht : ∀ r ∈ R, deg G r < T.demand r)
    (hw : Witness T D R Z i p U) (hx : x ∉ zone G 1 (insert p U))
    (hz : x ∉ zone G (T.radius+2) Z) (hd : T.demand x = 2)
    (hf : T.fixed.neighborSet x = ∅) (e : T.graph.Adj p x) :
    ∃ y, G.Adj x y ∧ Witness T D R Z (i+1) y (insert p U) := by
  obtain ⟨r,hr,⟨H,hh⟩,_⟩ := hw.data
  obtain ⟨y,hg,hn,hdir⟩ := hh.pivot D h (ht r hr) ha hx hd e
  refine ⟨y,hg,⟨?_,?_,r,hr,⟨_,hh.rotate ha hx hf e hg hn⟩,by simp,?_⟩⟩
  · exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hw.few 1)
  · intro v hv
    rcases hv with rfl|hv
    · rintro ⟨z,hz',hn'⟩
      exact hz ⟨z,hz',((near_adj hg).trans hn').mono (by omega)⟩
    · exact hw.fresh _ hv
  · intro _ hfar
    exact ⟨H,p,x,hh,(hdir hfar).1,hf,(hdir hfar).2,e⟩

noncomputable def cuts (G : SimpleGraph V) :=
  {e ∈ (univ : Finset (V × V)) | G.Adj e.1 e.2}

lemma mem_cuts {y : V} : (x,y) ∈ cuts G ↔ G.Adj x y := by simp [cuts]

variable [DecidableEq V]

lemma out (h : Linear G) : Rotations.Bound (cuts G) Prod.fst 2 := by
  intro v
  have hh : (G.neighborSet v).toFinset.card ≤ 2 := by
    rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    exact h v
  apply le_trans _ hh
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ he
    obtain ⟨hi,hx⟩ := mem_filter.mp he
    change x = v at hx
    subst x
    exact Set.mem_toFinset.mpr (mem_cuts.mp hi)
  · exact fun _ ha _ hb he ↦ Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

lemma into (h : Linear G) : Rotations.Bound (cuts G) Prod.snd 2 := by
  intro v
  apply le_trans _ (out h v)
  apply card_le_card_of_injOn Prod.swap
  · intro e he
    exact mem_filter.mpr ⟨mem_cuts.mpr (mem_cuts.mp (mem_filter.mp he).1).symm,
      (mem_filter.mp he).2⟩
  · exact Prod.swap_injective.injOn

lemma clear {W : Finset V} (h : Rotations.Clear (cuts G) W x U) : x ∉ zone G 1 U := by
  rintro ⟨v,hv,hr,hd⟩
  apply h.2 v hv
  rcases Nat.eq_zero_or_pos (G.dist x v) with hh|hh
  · exact mem_insert.mpr (.inl (hr.dist_eq_zero_iff.mp hh))
  · exact mem_insert_of_mem (Rotations.mem_row.mpr
      (mem_cuts.mpr (dist_eq_one_iff_adj.mp (by omega))))

end Chvatal.Covers
