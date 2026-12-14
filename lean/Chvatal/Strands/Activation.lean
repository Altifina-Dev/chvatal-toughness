import Chvatal.Strands.Result
import Chvatal.Strands.Branching
import Chvatal.Strands.Layers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An activation plan and its simultaneous use

A choice for a new position specifies the full rotation sequence. Its
touched strands are exactly the original components meeting the recorded
edge ends. Their union is used to test disjointness.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V I : Type*} {G F K B : SimpleGraph V} {A W : Set V} {l t s j n : ℕ}

structure Plan (G F : SimpleGraph V) (A W : Set V) (l t s j n : ℕ) where
  U : Set V
  contains : A ⊆ U
  inside : U ⊆ A ∪ W
  strands : SimpleGraph V
  valid : Original G U strands
  short : ∀ x ∈ U, {v | strands.Reachable x v}.ncard ≤ l+1
  trees : Trees G F (tips strands U) (W \ U) n
  contact : V → V
  adj : ∀ v, contact v ∈ A ∧ F.Adj v (contact v)
  load : ∀ x, ({v | contact v = x}.ncard : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ)
  aux : SimpleGraph V
  sub : strands ≤ aux
  host : aux ≤ G
  volume : ∀ x, (MakeSwitch.ball aux x (2*j+2)).ncard ≤ s^120
  options : A → Set V
  large : ∀ x, s^8 ≤ (options x).ncard
  change : ∀ x : A, options x → SimpleGraph V
  touched : ∀ x : A, options x → Set V
  trace : ∀ x : A, ∀ z : options x, Trace G strands aux x.val j z.val (change x z) (touched x z)

namespace Plan

variable (P : Plan G F A W l t s j n)

def used (x : A) (z : P.options x) := area P.strands (P.touched x z)

lemma available (x : A) : P.options x ⊆ P.U \ {x.val} := by
  intro z hz
  have p := P.trace x ⟨z, hz⟩
  exact ⟨p.inside P.valid.support p.moving, p.state.ne.symm⟩

lemma near (x : A) (z : P.options x) :
    P.touched x z ⊆ MakeSwitch.ball P.aux x.val (2*j+2) := by
  intro a ha
  obtain ⟨w, hw⟩ := (P.trace x z).nearby P.sub ha
  exact ⟨w, by omega⟩

lemma contains_end (x : A) (z : P.options x) :
    x.val ∈ P.used x z ∧ z.val ∈ P.used x z :=
  ⟨within_area _ (P.trace x z).fixed, within_area _ (P.trace x z).moving⟩

lemma close (x : A) (z : P.options x) : z.val ∈ MakeSwitch.ball P.aux x.val (2*j+2) :=
  P.near x z (P.trace x z).moving

variable [Finite V]

lemma frequency (v : V) : {x : A | v ∈ P.options x}.ncard ≤ s^120 := by
  refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (P.volume v)
  intro x hx
  obtain ⟨w, hw⟩ := P.close x ⟨v, hx⟩
  exact ⟨w.reverse, by rw [Walk.length_reverse]; exact hw⟩

lemma touched_strands (x : A) (z : P.options x) :
    (P.strands.connectedComponentMk '' P.touched x z).ncard ≤ 4*j+2 :=
  (Set.ncard_image_le).trans ((P.trace x z).small.trans (by omega))

lemma used_size (x : A) (z : P.options x) :
    (P.used x z).ncard ≤ (2*j+2) * (l+1) :=
  (area_size ((P.trace x z).inside P.valid.support) P.short).trans
    (Nat.mul_le_mul_right _ (P.trace x z).small)

theorem simultaneous (x : I → A) (z : ∀ i, P.options (x i))
    (disj : Pairwise fun i k ↦ Disjoint (P.used (x i) (z i)) (P.used (x k) (z k))) :
    Function.Injective (fun b : I × Bool ↦ if b.2 then (z b.1).val else (x b.1).val) ∧
    ∃ (H : SimpleGraph V) (Q : Set (SwitchPath G)),
      Activated G P.strands (names (fun i ↦ (x i).val) (fun i ↦ (z i).val)) H ∧
      Result H Q P.U (tips P.strands P.U) (names (fun i ↦ (x i).val) (fun i ↦ (z i).val)) ∧
      (∀ i, ∀ v ∈ P.used (x i) (z i), H.neighborSet v = (P.change (x i) (z i)).neighborSet v) ∧
      ∀ v, (¬∃ i, v ∈ P.used (x i) (z i)) → H.neighborSet v = P.strands.neighborSet v := by
  have ind : Independent G P.strands P.aux (fun _ ↦ j)
      (fun i ↦ (x i).val) (fun i ↦ (z i).val)
      (fun i ↦ P.change (x i) (z i)) (fun i ↦ P.touched (x i) (z i)) :=
    ⟨fun i ↦ P.trace (x i) (z i), disj⟩
  obtain ⟨H, hs, h₁, h₂⟩ := ind.combine P.valid
  obtain ⟨Q, hQ⟩ := hs.result P.valid
  exact ⟨ind.unique, H, Q, hs, hQ, h₁, h₂⟩

end Plan

end Chvatal.Strands
