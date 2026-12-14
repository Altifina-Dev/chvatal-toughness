import Chvatal.Sequence.Finish
import Chvatal.Sequence.Initial

/-!
# The path cover in Section 10

Each block contains the remaining vertices of all cores in one module.
The choices for that block depend on the paths produced so far, and
the final compatibility conclusion holds across its different cores.
-/

namespace Chvatal

open Assembly Sequence
open scoped Classical

universe u

theorem sequential : Sequential.{u} := by
  intro V I _ _ G R Q W _ e A B C rel hdis hs hQ he hf hev hb
  obtain ⟨H,h,ha,hl,hr,ho,hx⟩ := initial hQ (Set.iUnion_subset hs) he
  have h₀ : Stage G R (Access.pairedEnds Q) e C rel ∅ H := by
    refine ⟨h,ha,hl,hr,ho,?_,?_⟩
    · exact fun i _ x ↦ hx _ (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)
    · simp
  obtain ⟨K,hK⟩ := stages hdis hs hf hev hb h₀ Finset.univ
  exact ⟨K,hK.finish hs⟩

end Chvatal
