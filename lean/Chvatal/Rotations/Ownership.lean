import Chvatal.Layers
import Mathlib.Data.Finset.Prod

/-!
# Orienting the offers

Hall's theorem charges every arc to one of its two endpoints, with
at most b charges per vertex. Splitting according to whether the
charge is at the tail or at the head gives the two degree estimates.
Parallel arcs have distinct indices.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
    {J : Finset E} {f g : E → V} {b : ℕ}

def Sparse (J : Finset E) (f g : E → V) (b : ℕ) :=
  ∀ U : Finset V, #{e ∈ J | f e ∈ U ∧ g e ∈ U} ≤ b*U.card

def Bound (J : Finset E) (f : E → V) (b : ℕ) :=
  ∀ v, #{e ∈ J | f e = v} ≤ b

omit [DecidableEq E] in
lemma Bound.subset {K : Finset E} (h : Bound J f b) (hs : K ⊆ J) : Bound K f b := by
  intro v
  exact (card_le_card (filter_subset_filter _ hs)).trans (h v)

theorem ownership (h : Sparse J f g b) :
    ∃ L ⊆ J, Bound L f b ∧ Bound (J \ L) g b := by
  let O (e : J) := ({f e.val,g e.val} : Finset V) ×ˢ (univ : Finset (Fin b))
  have hall (A : Finset ↥J) : A.card ≤ (A.biUnion O).card := by
    let U := A.biUnion (fun e ↦ ({f e.val,g e.val} : Finset V))
    have hh : A.image Subtype.val ⊆ {e ∈ J | f e ∈ U ∧ g e ∈ U} := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨e.property,mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩,
        mem_biUnion.mpr ⟨e,he,mem_insert_of_mem (mem_singleton_self _)⟩⟩
    have hu : U ×ˢ (univ : Finset (Fin b)) ⊆ A.biUnion O := by
      intro p hp
      obtain ⟨hv,hi⟩ := mem_product.mp hp
      obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨e,he,mem_product.mpr ⟨hv,hi⟩⟩
    have he := (card_le_card hh).trans (h U)
    rw [card_image_of_injective _ Subtype.val_injective] at he
    have ht := card_le_card hu
    rw [card_product,card_univ,Fintype.card_fin,mul_comm] at ht
    exact he.trans ht
  obtain ⟨z,hz,hz'⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp hall
  let L := {e ∈ J | ∃ he : e ∈ J, (z ⟨e,he⟩).1 = f e}
  have hc (K : Finset E) (hs : K ⊆ J) (v : V)
      (hv : ∀ i, ∀ hi : i ∈ K, (z ⟨i,hs hi⟩).1 = v) : K.card ≤ b := by
    rw [← Fintype.card_fin b,← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun i : K ↦ (z ⟨i.val,hs i.property⟩).2)
    intro i j he
    exact Subtype.ext (congrArg (fun e : J ↦ e.val) (hz (Prod.ext
      ((hv i.val i.property).trans (hv j.val j.property).symm) he)))
  have hs : L ⊆ J := filter_subset _ _
  refine ⟨L,hs,?_,?_⟩
  · intro v
    apply hc _ ((filter_subset _ _).trans hs) v
    intro i hi
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    obtain ⟨_,_,hz⟩ := mem_filter.mp hl
    exact hz.trans he
  · intro v
    apply hc _ ((filter_subset _ _).trans sdiff_subset) v
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hi'
    have hh := (mem_product.mp (hz' ⟨i,hj⟩)).1
    rcases mem_insert.mp hh with h'|h'
    · exact (hn (mem_filter.mpr ⟨hj,hj,h'⟩)).elim
    · exact (mem_singleton.mp h').trans he

end Chvatal.Rotations
