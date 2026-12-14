import Chvatal.Cuts.Compare

/-! # Passing a power bound to a graph with leaves removed -/

namespace Chvatal

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {A : Set V} {d c : ℝ}

theorem reachable_among_nonleaves
    (hl : ∀ x ∉ A, (G.neighborSet x).Subsingleton)
    (u v : A) (hr : G.Reachable u.val v.val) : (G.induce A).Reachable u v := by
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hs : ∀ w ∈ p.support, w ∈ A := by
    intro w hw
    by_contra hn
    have hu : w ≠ u.val := fun h ↦ hn (h.symm ▸ u.property)
    have hv : w ≠ v.val := fun h ↦ hn (h.symm ▸ v.property)
    exact hp.not_mem_support_of_subsingleton_neighborSet hu hv (hl w hn) hw
  exact (p.induce A hs).reachable

variable [Finite V]

/-- Restricting to any set containing every nonleaf preserves P(d,c).
The supplied graph may differ on the edges at omitted vertices. -/
theorem Power.restrict (h : Power H d c) (hd : 0 ≤ d)
    (ha : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y ↔ H.Adj x y)
    (hl : ∀ x ∉ A, (H.neighborSet x).Subsingleton) :
    Power (G.induce A) d c := by
  intro S
  let Z := Subtype.val '' S
  let F := (G.induce A).induce Sᶜ
  let K := H.induce Zᶜ
  let L : Set ↥(Zᶜ) := Subtype.val ⁻¹' A
  have hin (x : ↥(Sᶜ)) : x.val.val ∈ Zᶜ := by
    rintro ⟨y,hy,he⟩
    exact x.property ((Subtype.ext he : y = x.val) ▸ hy)
  let f : F →g K := ⟨fun x ↦ ⟨x.val.val,hin x⟩,fun {x y} e ↦
    (ha _ x.val.property _ y.val.property).mp e⟩
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext
    (congrArg (fun x : ↥(Zᶜ) ↦ x.val) he))
  have hs (x : ↥(Zᶜ)) (hx : x ∉ L) : (K.neighborSet x).Subsingleton := by
    intro y hy z hz
    exact Subtype.ext (hl x.val hx hy hz)
  have hout (x : L) : (⟨x.val.val,x.property⟩ : A) ∈ Sᶜ := fun he ↦
    x.val.property ⟨_,he,rfl⟩
  let g : K.induce L →g F := ⟨fun x ↦ ⟨_,hout x⟩,fun {x y} e ↦
    (ha _ x.property _ y.property).mpr e⟩
  have hr (x y : ↥(Sᶜ)) (e : K.Reachable (f x) (f y)) : F.Reachable x y :=
    (reachable_among_nonleaves hs ⟨f x,x.val.property⟩ ⟨f y,y.val.property⟩ e).map g
  obtain ⟨B,hb,hc⟩ := h Z
  obtain ⟨D,hD,he⟩ := Cuts.compare_hom hd f hf hr hb
  refine ⟨D,hD,he.trans ?_⟩
  rw [show Z.ncard = S.ncard from Set.ncard_image_of_injective S Subtype.val_injective] at hc
  exact hc

end Chvatal
