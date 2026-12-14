import Chvatal.Cuts.Matching
import Chvatal.Cuts.Fibres

/-! # The internal tests for cells -/

namespace Chvatal.Cuts

open Finset Join.Sample
open scoped Classical

variable {V X : Type*} [DecidableEq V] {cell : V → X} {G : SimpleGraph V}
    {T : SimpleGraph X} {U : Set X} {r j a k : ℕ}

def Represents (G : SimpleGraph V) (H : SimpleGraph X) (cell : V → X) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → cell x = cell y ∨ H.Adj (cell x) (cell y)

variable [Finite V] [Finite X]

theorem cell_internal (ht : T.Connected) (hp : U ≠ Set.univ)
    (ha : cost T U = a) (ha' : 0 < a) (hn : ¬ Weak G cell r j U)
    (hj : 0 < j) {θ : ℝ} (hθ : 0 < θ) (hr : θ ≤ 1)
    (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k) :
    ∃ B : Finset (Finset (V × V)), B.card ≤ k * a ∧ (∀ M ∈ B, LeafTest G (cell ⁻¹' U) j M) ∧
      ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
        (∀ M ∈ B, θ * M.card ≤ ((retain M A).card : ℝ)) →
        ∀ Z Y, Slice H r Z Y → U ⊆ Y → False := by
  let _ := Fintype.ofFinite (Atom T U)
  have hc : Fintype.card (Atom T U) ≤ a := by
    rw [← Nat.card_eq_fintype_card, ← ha]
    exact atoms_le ht hp
  obtain ⟨L,hl,he⟩ := strong_tests (strong_of_not_weak T hn) hj hθ hr hc ha' hk
  let f (M : Test (G.induce (cell ⁻¹' U)) j) := M.matching Subtype.val
  refine ⟨L.image f,card_image_le.trans hl,?_,?_⟩
  · intro N hN
    obtain ⟨M,_,rfl⟩ := mem_image.mp hN
    exact leaf_test M
  intro A H hle hpr htest Z Y hs hu
  obtain ⟨p,hp',hpc⟩ := partition_of_slice hs hle hu
  have hh (M : Test (G.induce (cell ⁻¹' U)) j) (hm : M ∈ L) :
      θ * j ≤ ((M.retained (Subtype.val ⁻¹' (A : Set V))).card : ℝ) := by
    have := htest _ (mem_image_of_mem f hm)
    unfold f at this
    rwa [M.matching_card Subtype.val_injective, M.matching_retained Subtype.val_injective] at this
  obtain ⟨x,hx,y,hy,e,hne⟩ := he _ hh p hp'
  let u : U := ⟨cell x.val, x.property⟩
  let v : U := ⟨cell y.val, y.property⟩
  apply hne
  change p ((T.induce U).connectedComponentMk u) = p ((T.induce U).connectedComponentMk v)
  rcases hpr _ hx _ hy e with heq | hadj
  · rw [show u = v from Subtype.ext heq]
  · exact hpc u v hadj

end Chvatal.Cuts
