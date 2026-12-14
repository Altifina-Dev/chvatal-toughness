import Chvatal.Covers.Zone
import Chvatal.Covers.Best

/-!
# Data retained by a witness

The change since the start can be realized on the closed neighborhood
of the visited set. When the last position is far from all earlier
positions, we retain the preceding change and the last directed cut.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] {T : Setup V} {G H : SimpleGraph V}
    {D : Direction G} {R U Z : Set V} {r p x : V} {i : ℕ}

structure Change (T : Setup V) (G H : SimpleGraph V) (r p : V) (U : Set V) : Prop where
  start : r ∈ U
  last : p ∈ U
  legal : Legal T H
  edit : Edit G H (zone G 1 U)
  shift : Shift G H r p

def Remote (G : SimpleGraph V) (a : ℕ) (p : V) (U : Set V) :=
  ∀ y ∈ U, ¬ Near G (a+2) p y

def Previous (T : Setup V) (D : Direction G) (r p : V) (U : Set V) :=
  ∃ (H : SimpleGraph V) (v x : V), Change T G H r v U ∧ x ∈ full G ∧
    T.fixed.neighborSet x = ∅ ∧ D.next x = p ∧ T.graph.Adj v x

structure Witness (T : Setup V) (D : Direction G) (R Z : Set V)
    (i : ℕ) (p : V) (U : Set V) : Prop where
  few : U.ncard ≤ i
  fresh : ∀ v ∈ insert p U, v ∉ zone G (T.radius+1) Z
  data : ∃ r ∈ R, (∃ H, Change T G H r p (insert p U)) ∧
    (i = 0 → p = r) ∧ (0 < i → Remote G T.radius p U → Previous T D r p U)

lemma seed (h : Best T G) (D : Direction G) (hr : r ∈ R)
    (hz : r ∉ zone G (T.radius+1) Z) :
    Witness T D R Z 0 r ∅ := by
  refine ⟨by simp,?_,r,hr,⟨G,Set.mem_insert _ _,Set.mem_insert _ _,h.toLegal,
    Edit.refl _ _,fun _ ↦ rfl⟩,fun _ ↦ rfl,fun hn ↦ (Nat.lt_irrefl _ hn).elim⟩
  simpa using hz

lemma Change.current (h : Change T G H r p U) (hb : Best T G)
    (hr : deg G r < T.demand r) : Best T H ∧ deg H p < T.demand p :=
  ⟨hb.shift h.legal h.shift hr,h.shift.destination T hb.fits hr⟩

end Chvatal.Covers
