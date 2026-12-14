import Chvatal.Access.Middle
import Chvatal.Access.Join

/-!
# Exit paths and a tree on the switches

An even positive number of disjoint switches and the 411 trees through
their exits suffice. The second theorem applies this to the switches
and attachments already chosen by the supply lemma.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V I : Type*} [Finite V] [Finite I] [Nonempty I]
    {G F : SimpleGraph V} {E S T : Set V}

theorem ExitSystem.paths (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (P : ExitSystem G (ExitLists.allExits W) E) (even : Even (Nat.card I)) :
    Nonempty (ExitPaths W E) :=
  ExitSystem.exit_paths W disj P even P.full

theorem Supply.paths {W : I → Rooted G} {D : Reserved G E (Fin 411)}
    (C : Supply W S T D F) (se : Disjoint S E) (even : Even (Nat.card I)) :
    Nonempty (ExitPaths (fun b ↦ (C.choice b).item.switch) E) :=
  C.exit_paths se even (C.system se).full

end Chvatal.Access
