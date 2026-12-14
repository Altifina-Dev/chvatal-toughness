import Chvatal.Covers.Common
import Chvatal.Covers.Extend
import Chvatal.Covers.Links

/-! # The witness arena of a cover -/

namespace Chvatal.Covers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {T : Setup V} {G : SimpleGraph V}
    {A Z : Set V} {R W : Finset V} {N : ℕ}

def width (T : Setup V) := 2*(T.radius+2)

noncomputable def arena (h : Best T G) (D : Direction G)
    (ha : 1 ≤ T.radius) (hd : ∀ x ∈ A, T.demand x = 2)
    (hf : ∀ x ∈ A, T.fixed.neighborSet x = ∅)
    (ht : ∀ r ∈ R, deg G r < T.demand r)
    (hs : ∀ r ∈ R, ∀ s ∈ R, G.Reachable r s → r = s)
    (hz : ∀ r ∈ R, r ∉ zone G (T.radius+1) Z)
    (hc : ∀ i, i ≤ N → ∀ v U, Witness T D R Z i v U → v ∈ W) :
    Rotations.Arena T.graph A R (zone G (T.radius+2) Z).toFinset W
      (rep (key G (width T))) (width T * 2) N where
  cuts := cuts G
  out := out h.linear
  into := into h.linear
  close := links G (width T)
  near := neighbors G (by unfold width; omega)
  size := band_bound h.linear (by unfold width; omega)
  allowed := Witness T D R Z
  start v hv := seed h D hv (hz v hv)
  confined := hc
  common := by
    intro i _ p q e U B hp hq
    by_contra hn
    apply Witness.common h ha ht hs hp hq e
    · intro u hu v hv he
      rcases hv with rfl|hv
      · exact hn (.inr (.inl ⟨u,hu,he.link⟩))
      · exact hn (.inl ⟨u,hu,v,hv,he.link⟩)
    · intro v hv u hu he
      rcases hu with rfl|hu
      · exact hn (.inr (.inr ⟨v,hv,he.symm.link⟩))
      · exact hn (.inl ⟨u,hu,v,hv,he.symm.link⟩)
  extend := by
    intro i _ p U hw x hx e hh
    have hz' : x ∉ zone G (T.radius+2) Z := fun he ↦ hh.1 (Set.mem_toFinset.mpr he)
    obtain ⟨y,hy,hw'⟩ := hw.extend h ha ht (clear hh) hz' (hd x hx) (hf x hx) e
    exact ⟨y,mem_cuts.mpr hy,hw'⟩

end Chvatal.Covers
