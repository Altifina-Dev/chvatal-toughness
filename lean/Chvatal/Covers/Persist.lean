import Chvatal.Covers.Edit
import Chvatal.Strands.Edit

/-! # Separation persists after either change -/

namespace Chvatal.Covers

open SimpleGraph Strands
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {X Y Z : Set V} {a : ℕ} {x y : V}

lemma Apart.own (h : Apart G a X Y) (he : Edit G H X) : Apart H a X Y :=
  fun x hx y hy hn ↦ h.symm y hy x hx (he.pull (h.symm y hy) hn.symm)

lemma Apart.other (h : Apart G a X Y) (he : Edit G H Y) : Apart H a X Y :=
  (h.symm.own he).symm

lemma Apart.union (h : Apart G a X Y) (h' : Apart G a X Z) :
    Apart G a X (Y ∪ Z) := fun x hx y hy ↦ hy.elim (h x hx y) (h' x hx y)

lemma Apart.ne (h : Apart G a X Y) (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y :=
  fun he ↦ Set.disjoint_left.mp h.disjoint hx (he.symm ▸ hy)

lemma Near.sub (hh : H ≤ G) (hn : Near H a x y) : Near G a x y := by
  obtain ⟨p,hp⟩ := hn.1.exists_walk_length_eq_dist
  refine ⟨hn.1.mono hh,(dist_le (p.mapLe hh)).trans ?_⟩
  rw [Walk.length_mapLe,hp]
  exact hn.2

lemma edit_join (G : SimpleGraph V) (x y : V) (hx : x ∈ X) (hy : y ∈ X) :
    Edit G (G ⊔ edge x y) X := by
  intro v hv
  exact (add_neighbors G (fun h : v = x ↦ hv (h.symm ▸ hx)) (fun h : v = y ↦ hv (h.symm ▸ hy))).symm

lemma edit_cut (G : SimpleGraph V) (x y : V) (hx : x ∈ X) (hy : y ∈ X) :
    Edit G (cut G x y) X := by
  intro v hv
  exact (cut_neighbors G (fun h : v = x ↦ hv (h.symm ▸ hx)) (fun h : v = y ↦ hv (h.symm ▸ hy))).symm

end Chvatal.Covers
