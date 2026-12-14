import Chvatal.Modules.Trim
import Chvatal.Modules.Palette

/-!
# Factor lists lifted from a family of parts

Each family adds exactly one row per local vertex. Its incidence
at any ambient vertex is at most the common factor degree. The
intersection counts agree under pullback along the embedding.
-/

namespace Chvatal.Modules

open Finset SimpleGraph Join.Sample ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [DecidableEq V] [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} {b f : ℕ}

def factorLists (e : W ↪ V) (F : SimpleGraph W) :=
  Set.range (fun x ↦ (offers F univ x).image e)

omit [DecidableEq W] in
lemma factor_bank (e : W ↪ V) (hb : b ≤ f)
    (hd : ∀ x, (F.neighborSet x).ncard = f) : Bank (factorLists e F) b f f := by
  constructor
  · rintro _ ⟨x, rfl⟩
    rw [card_image_of_injective _ e.injective, factor_card hd]
    exact ⟨hb, le_refl _⟩
  · intro y
    by_cases hn : ∃ v, e v = y
    · obtain ⟨v, rfl⟩ := hn
      have hs : {D | D ∈ factorLists e F ∧ e v ∈ D} ⊆
          (fun x ↦ (offers F univ x).image e) '' F.neighborSet v := by
        rintro _ ⟨⟨x, rfl⟩, hx⟩
        obtain ⟨z, hz, he⟩ := mem_image.mp hx
        rw [e.injective he] at hz
        exact ⟨x, (mem_filter.mp hz).2.symm, rfl⟩
      exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans (hd v).le)
    · have he : {D | D ∈ factorLists e F ∧ y ∈ D} = ∅ := by
        ext D
        refine iff_of_false ?_ (Set.notMem_empty _)
        rintro ⟨⟨x, rfl⟩, hy⟩
        obtain ⟨z, _, hz⟩ := mem_image.mp hy
        exact hn ⟨z,hz⟩
      simp [he]

omit [DecidableEq W] in
lemma row_count (e : W ↪ V) (Y : Finset V) (x : W) :
    ((offers F univ x).image e ∩ Y).card = (offers F (part e Y) x).card := by
  have he : (offers F univ x).image e ∩ Y = (offers F (part e Y) x).image e := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, hy'⟩ := mem_inter.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_part.mpr hy', (mem_filter.mp hz).2⟩, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz'⟩), mem_part.mp hz⟩
  rw [he, card_image_of_injective _ e.injective]

end

end Chvatal.Modules
