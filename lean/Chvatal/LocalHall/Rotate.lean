import Chvatal.LocalHall.Triples
import Chvatal.Strands.Side

/-!
# One rotation at a fresh triple

The demand is two at ordinary vertices and may be one at personal
leaves. A name counts for one unit of the demand. The cut is made
towards the moving name when the pivot is on its path. Every other
center keeps exactly its previous neighbors.
-/

noncomputable section

namespace Chvatal.LocalHall

open Finset SimpleGraph Strands
open scoped Classical

variable {V N : Type*} [Fintype N] {F H J P : SimpleGraph V} {B C : Set V}
    {β : ℝ} {f : ℕ} {d : V → ℕ} {x : N → V}

structure Cover (J P : SimpleGraph V) (d : V → ℕ) (x : N → V) (H : SimpleGraph V) : Prop where
  sub : H ≤ J
  prescribed : P ≤ H
  acyclic : H.IsAcyclic
  degree : ∀ v, (H.neighborSet v).ncard + ∑ n, hit v (x n) = d v

def Triples.Fresh (T : Triples F B C β f) (H : SimpleGraph V) (c : T.centers) :=
  H.neighborSet c.val = Set.range (fun b => (T.side (c,b)).val)

variable [Finite V]

theorem Cover.rotate (h : Cover J P d x H) (T : Triples F B C β f) (n : N)
    (c : T.centers) (hc : T.Fresh H c) (hnew : J.Adj c.val (x n))
    (hout : x n ∉ T.centers) (hpre : P.neighborSet c.val = ∅) :
    ∃ (b : Fin 2) (H' : SimpleGraph V),
      Cover J P d (Function.update x n (T.side (c,b)).val) H' ∧
      ∀ a : T.centers, a ≠ c → T.Fresh H a → T.Fresh H' a := by
  have hh : ∃ y, H.Adj c.val y ∧ ¬ (cut H c.val y).Reachable c.val (x n) := by
    by_cases hr : H.Reachable c.val (x n)
    · exact cut_towards h.acyclic hnew.ne hr
    · have he : (T.side (c,0)).val ∈ H.neighborSet c.val := hc.symm ▸
        (show (T.side (c,0)).val ∈ Set.range (fun b => (T.side (c,b)).val) from ⟨0,rfl⟩)
      exact ⟨_, he, fun h => hr (h.mono (deleteEdges_le _))⟩
  obtain ⟨y, hy, hcut⟩ := hh
  have hmem : y ∈ Set.range (fun b => (T.side (c,b)).val) :=
    hc ▸ (show y ∈ H.neighborSet c.val from hy)
  obtain ⟨b, rfl⟩ := hmem
  let z := (T.side (c,b)).val
  let D := cut H c.val z
  have hd : D ≤ H := deleteEdges_le _
  have hp : P ≤ D := by
    intro v w he
    apply deleteEdges_adj.mpr
    refine ⟨h.prescribed he, ?_⟩
    intro hh
    have hh' : s(v,w) = s(c.val,z) := hh
    have hfalse : ∀ y, ¬ P.Adj c.val y := by
      intro y hv
      have hh : y ∈ P.neighborSet c.val := hv
      rw [hpre] at hh
      exact hh
    rcases Sym2.eq_iff.mp hh' with h₁ | h₁
    · exact hfalse _ (h₁.1 ▸ he)
    · exact hfalse _ (h₁.2 ▸ he.symm)
  refine ⟨b, D ⊔ edge c.val (x n), ⟨sup_le (hd.trans h.sub)
    ((edge_le_iff J).mpr (.inr hnew)), hp.trans le_sup_left,
    (h.acyclic.anti hd).sup_edge_of_not_reachable hcut, ?_⟩, ?_⟩
  · intro v
    have hdeg := cut_degree hy v
    have hn := h.degree v
    rw [add_degree hnew.ne (fun e => hcut e.reachable)]
    rw [← sum_erase_add _ _ (mem_univ n), Function.update_self]
    rw [← sum_erase_add _ _ (mem_univ n)] at hn
    have he : ∑ i ∈ univ.erase n, hit v (Function.update x n z i) =
        ∑ i ∈ univ.erase n, hit v (x i) := by
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    dsimp only [D, z] at he hdeg ⊢
    rw [he]
    omega
  · intro a ha hprev
    have ha' : a.val ≠ c.val := fun h => ha (Subtype.ext h)
    have hz : a.val ≠ z :=
      fun h => Set.disjoint_left.mp T.apart (T.subset a.property)
        (h.symm ▸ (T.side (c,b)).property)
    have hx : a.val ≠ x n := fun h => hout (h ▸ a.property)
    unfold Triples.Fresh
    rw [add_neighbors _ ha' hx, cut_neighbors _ ha' hz]
    exact hprev

end Chvatal.LocalHall
