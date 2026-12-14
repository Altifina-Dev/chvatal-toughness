import Chvatal.Cuts.AllScales
import Chvatal.Cuts.Leaves

/-!
# The leaves assertion of the cut lemma

The uniform constant works for every exponent in [1/4,1].
The auxiliary graph need only be connected with bounded degree.
-/

namespace Chvatal.Cuts

open Finset Join.Sample
open scoped Classical

universe u

theorem leaf_tests (c : ℝ) (Δ k : ℕ) {θ ζ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hz : 0 < ζ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type u} [Finite V] [DecidableEq V]
      {G T : SimpleGraph V} {d : ℝ}, 1/4 ≤ d → d ≤ 1 → Power G d c →
      T.Connected → (∀ v, (T.neighborSet v).ncard ≤ Δ) →
      ∃ W : Tests V, Bundle k ζ W ∧ (∀ M ∈ W, ∀ e ∈ M, G.Adj e.1 e.2) ∧
        ∀ (A : Finset V) (H : SimpleGraph V), T ≤ H → Preserves G H A →
          (∀ M ∈ W, θ * M.card ≤ ((retain M A).card:ℝ)) → Power H (d-1/4) c' := by
  let h := 1 / (200*(1+2*|c|))
  have hh : 0 < h := by unfold h; positivity
  have hh' : 200*h*(1+2*|c|) ≤ 1 := by
    unfold h
    apply le_of_eq
    field_simp
  obtain ⟨L,hL⟩ := exists_nat_gt (2/θ * 12)
  have hl : 1 ≤ L := by
    have hhL : 0 < (L:ℝ) := lt_trans (by positivity) hL
    exact Nat.cast_pos.mp hhL
  let D := max (max 1 (k:ℝ)) ((Real.log (factor L) + 40)/ζ)
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hk : (k:ℝ) ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD' : Real.log (factor L) + 40 ≤ ζ * D := by
    rw [mul_comm,← div_le_iff₀ hz]
    exact le_max_right _ _
  refine ⟨loss Δ D h θ,loss_pos hh hD hθ Δ,?_⟩
  intro V _ _ G T d hd hd' hg ht hdeg
  exact all_scales ht hdeg hg hd hd' hθ hθ' hz hh hh' hl hL.le hD hk hD'

def overlay {V : Type*} [DecidableEq V] (T G : SimpleGraph V) (A : Finset V) :
    SimpleGraph V where
  Adj x y := T.Adj x y ∨ x ∈ A ∧ y ∈ A ∧ G.Adj x y
  symm := ⟨fun _ _ h ↦ h.elim (fun e ↦ .inl e.symm)
    (fun e ↦ .inr ⟨e.2.1,e.1,e.2.2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun e ↦ e.ne rfl) (fun e ↦ e.2.2.ne rfl)⟩

theorem leaf_transfer (c : ℝ) : Transfer.{u} c := by
  intro Δ k θ ζ hθ hθ' hz
  obtain ⟨c',hc',hp⟩ := leaf_tests.{u} c Δ k hθ hθ' hz
  refine ⟨c',hc',?_⟩
  intro V _ _ G T d hd hg hle ht hdeg
  have hd₀ : 1/4 ≤ d := by rcases hd with h|h <;> linarith
  have hd₁ : d ≤ 1 := by rcases hd with h|h <;> linarith
  obtain ⟨W,hw,_,hh⟩ := hp hd₀ hd₁ hg ht.connected hdeg
  refine ⟨W,hw,?_⟩
  intro A ha hs
  have he := hh A (overlay T G A) (fun _ _ e ↦ .inl e)
    (fun _ hx _ hy e ↦ .inr ⟨hx,hy,e⟩) hs
  apply he.restrict (by linarith)
  · intro x hx y hy
    exact ⟨fun e ↦ .inr ⟨hx,hy,e⟩,fun e ↦ e.elim (fun f ↦ hle f) (fun f ↦ f.2.2)⟩
  · intro x hx y hy z hz'
    exact (Set.ncard_le_one_iff_subsingleton.mp (ha x hx).le)
      (Or.resolve_right hy (fun e ↦ hx e.1)) (Or.resolve_right hz' (fun e ↦ hx e.1))

end Chvatal.Cuts
