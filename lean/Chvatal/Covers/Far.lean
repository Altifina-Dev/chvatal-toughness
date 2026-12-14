import Chvatal.Covers.Best

/-!
# Adjacent final positions rule out separated changes

This also covers two starts on distinct components with no rotations.
-/

namespace Chvatal.Covers

open SimpleGraph Strands

variable {V : Type*} [Fintype V] {T : Setup V} {G H K : SimpleGraph V}
    {X Y : Set V} {x y u v : V}

theorem Best.far (h : Best T G) (hr : 1 ≤ T.radius)
    (hx : deg G x < T.demand x) (hy : deg G y < T.demand y)
    (hx' : x ∈ X) (hy' : y ∈ Y) (hu : u ∈ X) (hv : v ∈ Y)
    (hl : Legal T H) (hk : Legal T K)
    (he : Edit G H X) (he' : Edit G K Y)
    (hs : Shift G H x u) (hs' : Shift G K y v)
    (ha : Apart G T.radius X Y) : ¬ T.graph.Adj u v := by
  intro e
  obtain ⟨D,hd,hc⟩ := hl.pair hk he he' ha
  have hn := ((ha.own he).other hc.left) u hu v hv
  have hn' : ¬ D.Adj u v := fun h ↦ hn ((near_adj h).mono hr)
  apply h.impossible (hd.join e hn) hx hy (ha.ne hx' hy')
  intro w
  rw [show deg (D ⊔ edge u v) w = deg D w + (hit w u + hit w v) from add_degree e.ne hn' w]
  have h₁ := hc.sum w
  have h₂ := hs w
  have h₃ := hs' w
  omega

end Chvatal.Covers
