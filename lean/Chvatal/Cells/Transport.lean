import Chvatal.Modules
import Chvatal.Cells.Collector
import Chvatal.Rotations.Private

/-!
# Changes of vertex type in the assembly

The chosen marks in one module have their own vertex type.
The isomorphism to the induced graph on their image preserves
the sizes of all components after deletion and the independent
set expansion. The sparsity statement is used for both the
module and embedded unions of cores.
-/

namespace Chvatal.Assembly

open Finset SimpleGraph Modules
open scoped Classical

universe u

variable {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {d c γ : ℝ} {m f t : ℕ}

lemma power_iso (e : G ≃g H) (h : Power G d c) : Power H d c := by
  intro S
  let T := e ⁻¹' S
  let φ : G.induce Tᶜ ≃g H.induce Sᶜ :=
    { toFun := fun x ↦ ⟨e x.val,x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val,by
        change e (e.symm y.val) ∉ S
        rw [e.apply_symm_apply]
        exact y.property⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_rel_iff' := by
        intro x y
        exact e.map_rel_iff }
  let g := φ.connectedComponentEquiv
  have he (z) : (g z).supp.ncard = z.supp.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact (Nat.card_congr (ConnectedComponent.isoEquivSupp φ z)).symm
  obtain ⟨B,hB,hc⟩ := h T
  have hh : g '' Bᶜ = (g '' B)ᶜ := by
    ext z
    obtain ⟨y,rfl⟩ := g.surjective z
    simp
  have ht : T.ncard = S.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective,Set.image_preimage_eq _ e.surjective]
  refine ⟨g '' B,⟨?_,?_⟩,?_⟩
  · rw [← hh,Set.ncard_image_of_injective _ g.injective]
    exact hB.1
  · intro x hx y
    obtain ⟨x,rfl⟩ := g.surjective x
    obtain ⟨y,rfl⟩ := g.surjective y
    rw [he,he]
    exact hB.2 _ (fun h ↦ hx ⟨x,h,rfl⟩) _
  · have hh' : (g '' B).toFinite.toFinset = B.toFinite.toFinset.image g := by
      ext; simp
    rw [hh',sum_image g.injective.injOn,← ht]
    simpa only [he] using hc

omit [Fintype V] [Fintype W] in
lemma image_iso (e : V ↪ W) (S : Set W) (he : Set.range e = S) :
    Nonempty (H.comap e ≃g H.induce S) := by
  let f (x : V) : S := ⟨e x,he ▸ Set.mem_range_self x⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h),?_⟩
    intro x
    have hh : x.val ∈ Set.range e := he.symm ▸ x.property
    obtain ⟨y,hy⟩ := hh
    exact ⟨y,Subtype.ext hy⟩
  exact ⟨⟨Equiv.ofBijective f hf,by intro x y; rfl⟩⟩

omit [Fintype V] in
lemma expansion_iso (e : G ≃g H) (h : ∀ I : Set V, G.IsIndepSet I →
    t * I.ncard ≤ (neighbors G I).ncard) :
    ∀ I : Set W, H.IsIndepSet I → t * I.ncard ≤ (neighbors H I).ncard := by
  intro I hi
  let A := e ⁻¹' I
  have ha : G.IsIndepSet A := by
    intro x hx y hy hn hxy
    exact hi hx hy (e.injective.ne hn) (e.map_rel_iff.mpr hxy)
  have he : A.ncard = I.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective,Set.image_preimage_eq _ e.surjective]
  have hs : e '' neighbors G A ⊆ neighbors H I := by
    rintro _ ⟨v,⟨x,hx,hxv⟩,rfl⟩
    exact ⟨e x,hx,e.map_rel_iff.mpr hxv⟩
  rw [← he]
  exact (h A ha).trans ((Set.ncard_image_of_injective _ e.injective).ge.trans
    (Set.ncard_le_ncard hs))

variable [DecidableEq V]

lemma expansion {P : Finset V} (h : ShortTrees.Expands G P t) :
    Rotations.Expands G (↑P : Set V) t := by
  intro I hi
  have hh := h I.toFinset (by rwa [Set.coe_toFinset])
  have he : (↑(I.toFinset.biUnion (ShortTrees.offers G P)) : Set V) =
      (↑P : Set V) ∩ neighbors G I := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
      exact ⟨(mem_filter.mp hy).1,x,Set.mem_toFinset.mp hx,(mem_filter.mp hy).2⟩
    · rintro ⟨hy,x,hx,hxy⟩
      exact mem_biUnion.mpr ⟨x,Set.mem_toFinset.mpr hx,mem_filter.mpr ⟨hy,hxy⟩⟩
  rwa [← he,Set.ncard_coe_finset,Set.ncard_eq_toFinset_card']

omit [DecidableEq V] in
lemma universal (h : Sparse G univ f m (γ * f)) : Cells.Universal G f m γ := by
  intro F hf hd X hx
  have hc : X.toFinset.card ≤ m := by rwa [← Set.ncard_eq_toFinset_card']
  have hh := h X.toFinset (subset_univ _) hc F hf (by
    intro x _
    rw [Join.offers_card]
    exact (Set.ncard_le_ncard Set.inter_subset_left).trans (hd _))
  rw [← Set.ncard_eq_toFinset_card',← Set.ncard_coe_finset,coe_edgeFinset,Set.coe_toFinset] at hh
  exact hh

end Chvatal.Assembly
