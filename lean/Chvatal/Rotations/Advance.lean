import Chvatal.Rotations.Menu
import Chvatal.Rotations.Arena
import Chvatal.Rotations.Seed

/-! # Doubling the mass while retaining both history bounds -/

namespace Chvatal.Rotations.Arena

open Finset
open scoped Classical

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {H : SimpleGraph V} {A : Set V} {T Z F : Finset V}
  {block : V → P} {N K t b d M i B : ℕ} {α ρ τ : ℝ}
  {g : Copy V t → V} {L : Level V W} (D : Arena H A T Z F block K N)

theorem advance (hi : i < N) (hk : 1 ≤ K) (hk' : K ≤ B)
    (hm : (1+t)*B ≤ M) (hr : Rates t (b+1) (d+1) α ρ τ)
    (hl : Lists H A b d M g) (he : Expands H A t)
    (h : D.Realizes i L) (hx : L.Invariant block ρ)
    (hz : Z.card ≤ 2*L.total) (hs : L.Small K B) :
    ∃ L' : Level V (Copy V t × W), D.Realizes (i+1) L' ∧ L'.Invariant block ρ ∧
      2*L.total ≤ L'.total ∧ L'.Small K ((1+2*t)*B) := by
  have hind : H.IsIndepSet {v | L.Frequent block τ v} :=
    L.independent hr.light D.near fun x y hxy a ha c hc ↦
      D.common i hi x y hxy _ _ (h x a ha) (h y c hc)
  obtain ⟨J,g',hd,ho,ha⟩ := hl.offers he hind
  let S := good (L.tickets J Prod.fst) (fun a ↦ g' a.1) (L.record Prod.fst) D.cuts Z
  have hsub : S ⊆ L.tickets J Prod.fst := filter_subset _ _
  obtain ⟨z,hz',hreal⟩ := D.choose hi h ha (S := S) (Subset.refl _) hr.scale
  let L' := L.advance Prod.fst hr.scale S z
  have bound (U : Set V) (hu : U.ncard ≤ K) :
      (1+t)*(active (L.including U)).card ≤ M :=
    (Nat.mul_le_mul_left _ (hs U hu)).trans hm
  have point (v : V) : ({v} : Set V).ncard ≤ K := by simpa using hk
  have hg : 2*L.total ≤ L'.total := by
    unfold L'
    rw [Level.advance_total]
    exact Level.growth hd ho hx hr D.into hz (fun v ↦ bound _ (point v))
  refine ⟨L',hreal,?_,hg,hs.step hk' hd.out D.out hr.scale hsub hz'⟩
  apply hx.step hr.pos (by linarith [hr.small])
    (Level.advance_cap hd hx hr D.into hsub hz') hg
  · exact fun v ↦ Level.advance_contract hd ho hr D.out D.into hsub hz' _ (bound _ (point v))
  · exact fun p ↦ Level.advance_contract hd ho hr D.out D.into hsub hz' _ (bound _ (D.size p))

end Chvatal.Rotations.Arena
