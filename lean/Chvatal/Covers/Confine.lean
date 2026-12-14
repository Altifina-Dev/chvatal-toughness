import Chvatal.Covers.Select
import Chvatal.Covers.Witness
import Chvatal.Rotations.Escape

/-!
# Every witness is a move available at the blocked state

The whole neighborhood of the visited positions fits in the budget.
Since the older changes include their source positions, avoiding their
neighborhoods automatically avoids those source names as well.
-/

namespace Chvatal.Covers

open Finset SimpleGraph
open scoped Classical

variable {V N : Type*} [Fintype V] [DecidableEq V] [Fintype N]
    {T : Setup V} {s : State T N} {L : Finset (Move N V)} {Q : Finset N}
    {k u i n : ℕ} {R W : Finset V} {F : Finset (Finset V)}
    {D : Direction s.graph} {v : V} {U : Set V}

lemma confine (h : (system T N ((n+1)*4)).Obstruction F k u s L Q W)
    (ht : ∀ r ∈ R, ∃ j ∈ Q, s.pos j = r)
    (hi : i ≤ n) (hw : Witness T D R (region L) i v U) : v ∈ W := by
  obtain ⟨r,hr,⟨H,hh⟩,_⟩ := hw.data
  obtain ⟨j,hj,rfl⟩ := ht r hr
  let X := zone s.graph 1 (insert v U)
  let m : Move N V := ⟨j,v,X⟩
  have hx : s.pos j ∈ X := zone_self _ _ _ hh.start
  have ha : Apart s.graph T.radius X (region L) := by
    rintro x ⟨p,hp,hn⟩ y hy he
    exact hw.fresh p hp ⟨y,hy,(hn.symm.trans he).mono (by omega)⟩
  have hm : m ∉ L := by
    intro hm
    exact Set.disjoint_left.mp ha.disjoint hx (area_in hm hx)
  have hc : X.ncard ≤ (n+1)*4 := by
    have hu := (Set.ncard_insert_le v U).trans (Nat.add_le_add_right (hw.few.trans hi) 1)
    exact (zone_bound s.best.linear 1 _).trans (Nat.mul_le_mul_right _ hu)
  have hL : Move.Usable s ((n+1)*4) L := h.usable
  have hg : Move.works s ((n+1)*4) m :=
    ⟨hx,zone_self _ _ _ hh.last,hc,H,hh.legal,hh.edit,hh.shift⟩
  apply h.confined m hm _ hj
  apply hL.add hg
  intro l hl
  have hh' := area_in hl (hL.each _ hl).1
  refine ⟨?_,ha.mono le_rfl (Set.Subset.refl X) (area_in hl)⟩
  intro he
  exact Set.disjoint_left.mp ha.disjoint hx
    (show s.pos j ∈ region L by rw [show j = l.src from he]; exact hh')

end Chvatal.Covers
