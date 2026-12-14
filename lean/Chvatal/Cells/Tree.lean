import Chvatal.Cells.Partition
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Rooted pieces give trees in the sense of Mathlib

The depth function bounds actual graph distances to the root.
Every tree edge is obtained from the parent step at a nonroot vertex.
-/

namespace Chvatal.Cells.Forest

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (F : Forest V) {X : Finset V} {r : V}

def graph (X : Finset V) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (F.parent x.val = y.val ∨ F.parent y.val = x.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem path_to_root (h : F.Rooted X r) (x : X) :
    ∃ p : (F.graph X).Walk x ⟨r, h.1⟩, p.length ≤ F.depth x.val := by
  by_cases he : x.val = r
  · have hh : x = ⟨r, h.1⟩ := Subtype.ext he
    rw [hh]
    exact ⟨.nil, Nat.zero_le _⟩
  obtain ⟨hp, hn⟩ := h.2 x.val x.property he
  let y : X := ⟨F.parent x.val, hp⟩
  obtain ⟨p, hh⟩ := path_to_root h y
  have ha : (F.graph X).Adj x y :=
    ⟨fun he => hn (congrArg Subtype.val he.symm), Or.inl rfl⟩
  exact ⟨.cons ha p, Nat.succ_le_of_lt (hh.trans_lt (F.decreases x.val hn))⟩
termination_by F.depth x.val
decreasing_by exact F.decreases x.val hn

theorem distance (h : F.Rooted X r) (x : X) :
    (F.graph X).dist x ⟨r, h.1⟩ ≤ F.depth x.val := by
  obtain ⟨p, hp⟩ := F.path_to_root h x
  exact (SimpleGraph.dist_le p).trans hp

theorem connected (h : F.Rooted X r) : (F.graph X).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨r, h.1⟩, ?_⟩
  intro x
  exact SimpleGraph.Reachable.symm ⟨(F.path_to_root h x).choose⟩

theorem isTree (h : F.Rooted X r) : (F.graph X).IsTree := by
  let root : X := ⟨r, h.1⟩
  let D := ({root}ᶜ : Set X)
  have he (x : D) : x.val.val ≠ r := fun he => x.property (Subtype.ext he)
  let parent (x : D) : X := ⟨F.parent x.val.val, (h.2 _ x.val.property (he x)).1⟩
  have ha (x : D) : (F.graph X).Adj x.val (parent x) :=
    ⟨fun hxy => (h.2 _ x.val.property (he x)).2 (congrArg Subtype.val hxy.symm), Or.inl rfl⟩
  let e (x : D) : (F.graph X).edgeSet := ⟨s(x.val, parent x), ha x⟩
  have hd (x y : X) (hxy : F.parent x.val = y.val) (hn : x ≠ y) : x ∈ D := by
    intro hx
    have hr : x.val = r := congrArg Subtype.val (show x = root from hx)
    have hh := F.depth_le (F.reaches h y.property)
    have hlt := F.decreases x.val (fun he => hn (Subtype.ext (he.symm.trans hxy)))
    rw [hxy, hr] at hlt
    exact hlt.not_ge hh
  have hsurj : Function.Surjective e := by
    rintro ⟨a, ha'⟩
    induction a using Sym2.inductionOn with
    | _ x y =>
      have hh : (F.graph X).Adj x y := ha'
      rcases hh.2 with he | he
      · refine ⟨⟨x, hd x y he hh.1⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨rfl, ?_⟩))⟩
        exact Subtype.ext he
      · refine ⟨⟨y, hd y x he hh.1.symm⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, ?_⟩))⟩
        exact Subtype.ext he
  have hc := F.connected h
  refine isTree_iff_connected_and_card.mpr
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hh := Nat.card_le_card_of_surjective e hsurj
  have hp := Set.ncard_add_ncard_compl ({root} : Set X)
  rw [Set.ncard_singleton] at hp
  change Nat.card (F.graph X).edgeSet ≤ ({root}ᶜ : Set X).ncard at hh
  omega

end Chvatal.Cells.Forest
