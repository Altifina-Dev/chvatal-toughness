import Chvatal.Covers.Best

/-!
# Attaching the two preceding ends

Two separated changes move the names to p and q. A third, separate
change frees one incidence at x and one at y. Adding px leaves q far
from the third change, so the second attachment qy is also safe.
-/

namespace Chvatal.Covers

open SimpleGraph Strands

variable {V : Type*} [Fintype V] {T : Setup V} {G H K B : SimpleGraph V}
    {X Y C : Set V} {r s p q x y : V}

theorem Best.attach (h : Best T G) (hr : 1 ≤ T.radius)
    (hr₁ : deg G r < T.demand r) (hs₁ : deg G s < T.demand s)
    (hr' : r ∈ X) (hs' : s ∈ Y) (hp : p ∈ X) (hq : q ∈ Y) (hx : x ∈ C) (hy : y ∈ C)
    (hl : Legal T H) (hk : Legal T K) (hb : Legal T B)
    (he : Edit G H X) (he' : Edit G K Y) (hc : Edit G B C)
    (hs : Shift G H r p) (ht : Shift G K s q)
    (hd : ∀ w, deg B w + (hit w x + hit w y) = deg G w)
    (ha : Apart G T.radius X Y) (ha' : Apart G T.radius X C)
    (ha'' : Apart G T.radius Y C) (e : T.graph.Adj p x) (f : T.graph.Adj q y) : False := by
  obtain ⟨A,hl',h₁⟩ := hl.pair hk he he' ha
  have hh : Edit G A (X ∪ Y) := he.trans h₁.left
  obtain ⟨D,hD,h₂⟩ := hl'.pair hb hh hc (ha'.symm.union ha''.symm).symm
  have hxc := (((ha'.own he).after (ha.own he) h₁.left).other h₂.left)
  have hyc := (((ha''.own he').after (ha.symm.own he') h₁.right).other h₂.left)
  have hyx := ((ha.symm.own he').other h₁.right).after
    ((ha''.own he').after (ha.symm.own he') h₁.right) h₂.left
  have hn := hxc p hp x hx
  have h₃ : Edit D (D ⊔ edge p x) (X ∪ C) := edit_join D p x (.inl hp) (.inr hx)
  have hn' := (hyc.after (hyx.union hyc) h₃) q hq y hy
  have hj := (hD.join e hn).join f hn'
  apply h.impossible hj hr₁ hs₁ (ha.ne hr' hs')
  intro w
  have h₄ : ¬ D.Adj p x := fun h ↦ hn ((near_adj h).mono hr)
  have h₅ : ¬ (D ⊔ edge p x).Adj q y := fun h ↦ hn' ((near_adj h).mono hr)
  have h₆ := add_degree e.ne h₄ w
  have h₇ := add_degree f.ne h₅ w
  have h₈ := h₁.sum w
  have h₉ := h₂.sum w
  have h₁₀ := hs w
  have h₁₁ := ht w
  have h₁₂ := hd w
  unfold deg at *
  omega

end Chvatal.Covers
