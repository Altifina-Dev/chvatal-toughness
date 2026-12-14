import Chvatal.Assembly.Supply
import Chvatal.Assembly.Blocks
import Chvatal.Covers
import Chvatal.Sequence

/-!
# Assembly and the spanning construction

Obtain the modules at a single threshold. In every module first
choose the activation plan, the extra roots and the conflicts.
The roots determine the switches and the remaining vertices.
Cover those vertices in sequence. Now the matching and the
activation argument give paths between all roots, with exactly
the required interiors. This supplies the spanning construction.
-/

namespace Chvatal

open SimpleGraph

universe u

namespace Assembly

open Modules
open scoped Classical

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ}

theorem assemble (D : Construction G d k C t f q γ ξ c) (hs : Setup.{u} d k C t f q γ ξ c) :
    ∃ I J : Type u, Nonempty (SwitchAssembly G I J) := by
  let L (i : Idx D) := Classical.choice (choose_local D i (ready_at D hs i))
  obtain ⟨I,r,M,R,hdis,hroots,hrem,hb,hsafe⟩ := prepared D hs L
  obtain ⟨H,T,hH,hend,hT⟩ := Choices.finish D hs L sequential R hb hsafe
  obtain ⟨K,hK⟩ := connections D L T hT
  obtain ⟨Z,hZ⟩ := hK.complete M hH hend hdis hroots hrem
  exact ⟨I,_,hZ.assembly⟩

end Assembly

theorem spanningConstruction : SpanningConstruction.{u} := by
  obtain ⟨t₀,ht₀,d,k,C,t,f,q,γ,ξ,c,hs,hm⟩ :=
    Assembly.setup.{u} (fun {_} hb ↦ short_quota hb)
  refine ⟨t₀,ht₀,?_⟩
  intro V _ _ G h
  obtain ⟨D⟩ := hm h
  exact Assembly.assemble D hs

end Chvatal
