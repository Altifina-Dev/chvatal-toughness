import Chvatal.Statement
import Chvatal.Main

/-!
# Passing to the real inequality

The natural number chosen before the graph in the main theorem
works unchanged as a real number. The cast preserves the cut
inequality, since the two cardinalities are finite.
-/

namespace Chvatal

universe u

theorem real_threshold : RealStatement.{u} := by
  refine ⟨(threshold : ℝ),by exact_mod_cast threshold_pos,?_⟩
  intro V _ _ G hn ht
  apply isHamiltonian G hn
  intro S hs
  exact_mod_cast ht S hs

end Chvatal
