import Chvatal.Access.Stages
import Chvatal.Access.Links

/-!
# Exit paths from a connection among the large groups

The only remaining connectivity input here concerns the 400 trees in
the middle of the construction. All other paths come from pairing
an even subset of the exits in a single tree.
-/

namespace Chvatal.Access

open SimpleGraph

universe u v

variable {V : Type u} {I : Type v} [Finite V] [Finite I] [Nonempty I]
    {G F : SimpleGraph V} {E S T : Set V}

theorem ExitSystem.exit_paths (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (P : ExitSystem G (ExitLists.allExits W) E)
    (even : Even (Nat.card I)) (join : Full.{u,v} G (ExitLists.allExits W) (P.area 10) 512) :
    Nonempty (ExitPaths W E) := by
  let U (i) := (W i).exits
  have groups := groups_exits W disj
  obtain ⟨Q, hQ, ends, hj⟩ := P.finish U groups rfl (even_exits W disj even) join
  obtain ⟨K, hK, ht⟩ := (hj.links_connected groups).exists_isTree_le
  exact ⟨⟨Q, hQ, ends, K, ht, fun _ _ e ↦ (hK e).2⟩⟩

theorem Supply.exit_paths {W : I → Rooted G} {D : Reserved G E (Fin 411)}
    (C : Supply W S T D F) (se : Disjoint S E)
    (even : Even (Nat.card I)) (join : Full.{u,v} G (exits C.choice) ((C.system se).area 10) 512) :
    Nonempty (ExitPaths (fun b ↦ (C.choice b).item.switch) E) := by
  refine ExitSystem.exit_paths _ ?_ (C.system se) even join
  exact fun b c h ↦ (C.separate h).mono Set.subset_union_left Set.subset_union_left

end Chvatal.Access
