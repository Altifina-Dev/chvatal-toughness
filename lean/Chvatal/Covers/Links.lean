import Chvatal.Covers.Bands
import Chvatal.Rotations.Pair

/-! # Each band has at most three neighbors, including itself -/

namespace Chvatal.Covers

open Finset SimpleGraph Rotations
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V} {r : ℕ}

noncomputable def links (G : SimpleGraph V) (r : ℕ) :=
  {e ∈ (univ : Finset (V × V)) |
    ∃ x y, Near G r x y ∧ rep (Covers.key G r) x = e.1 ∧ rep (Covers.key G r) y = e.2}

lemma Near.link (h : Near G r x y) :
    (rep (Covers.key G r) x,rep (Covers.key G r) y) ∈ links G r :=
  mem_filter.mpr ⟨mem_univ _,x,y,h,rfl,rfl⟩

lemma links_symm (h : (x,y) ∈ links G r) : (y,x) ∈ links G r := by
  obtain ⟨_,u,v,hh,hu,hv⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,v,u,hh.symm,hv,hu⟩

lemma links_info (h : (x,y) ∈ links G r) (hr : 0 < r) :
    base G x = base G y ∧ index G r y ≤ index G r x+1 ∧ rep (Covers.key G r) y = y := by
  obtain ⟨_,u,v,hh,hu,hv⟩ := mem_filter.mp h
  change _ = x at hu
  change _ = y at hv
  subst x y
  obtain ⟨hu₁,hu₂⟩ := Prod.mk.inj (rep_spec (Covers.key G r) u)
  obtain ⟨hv₁,hv₂⟩ := Prod.mk.inj (rep_spec (Covers.key G r) v)
  rw [hu₁,hv₁,hu₂,hv₂]
  exact ⟨(hh.key hr).1,(hh.key hr).2,rep_eq (rep_spec _ _)⟩

lemma neighbors (G : SimpleGraph V) (hr : 0 < r) : Neighbors (links G r) := by
  have hl : Bound (links G r) Prod.fst 3 := by
    intro x
    let j := index G r
    have hc : (Icc (j x - 1) (j x + 1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
    apply le_trans _ hc
    apply card_le_card_of_injOn (fun e ↦ j e.2)
    · rintro ⟨u,v⟩ h
      obtain ⟨he,hu⟩ := mem_filter.mp h
      change u = x at hu
      subst u
      have ha := (links_info he hr).2.1
      have hb := (links_info (links_symm he) hr).2.1
      apply mem_Icc.mpr
      change index G r x - 1 ≤ index G r v ∧ index G r v ≤ index G r x + 1
      omega
    · rintro ⟨u,v⟩ h ⟨u',w⟩ h' he
      obtain ⟨ha,hx⟩ := mem_filter.mp h
      obtain ⟨hb,hy⟩ := mem_filter.mp h'
      change u = x at hx
      change u' = x at hy
      subst u u'
      obtain ⟨hv,_,hv'⟩ := links_info ha hr
      obtain ⟨hw,_,hw'⟩ := links_info hb hr
      have hk : key G r v = key G r w := Prod.ext (hv.symm.trans hw) he
      exact Prod.ext rfl (hv'.symm.trans ((rep_eq hk).trans hw'))
  refine ⟨hl,fun v ↦ le_trans ?_ (hl v)⟩
  apply card_le_card_of_injOn Prod.swap
  · intro e he
    exact mem_filter.mpr ⟨links_symm (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  · exact Prod.swap_injective.injOn

end Chvatal.Covers
