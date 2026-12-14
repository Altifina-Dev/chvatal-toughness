import Chvatal.Cuts.Slice

/-!
# Merging the initial pieces of a slice

The family is prepared before the deletion Z is known. When a deletion
has been fixed, every subset of its slice automatically satisfies the
component order restriction. In particular every required merge is
available and has exactly the sum of the boundary sizes.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} [Finite V] {T H : SimpleGraph V} {U Y Z : Set V} {r J : ℕ}
    {F : Family V} {R : Lists V} {S : Finset (Set V)}

def Eligible (T : SimpleGraph V) (r a : ℕ) (U : Set V) :=
  Bounded T r U ∧ 0 < cost T U ∧ cost T U = a

def Generated (T : SimpleGraph V) (r J : ℕ) (F : Family V) (R : Lists V) :=
  ∀ a U, U ∈ F a ↔ Eligible T r a U ∧
    ((T.induce U).Connected ∨ ∃ b, Merged F R J a b U)

def overlap (T : SimpleGraph V) (R : Lists V) (U W : Set V) :=
  U ≠ W ∧ (R (cost T U) U ∩ R (cost T W) W).Nonempty

def Collection (T : SimpleGraph V) (F : Family V) (Y : Set V) (S : Finset (Set V)) :=
  bag S = Y ∧ Blocks T S ∧ ∀ U ∈ S, U ∈ F (cost T U)

omit [Finite V] in
lemma sub_bag (h : U ∈ S) : U ⊆ bag S :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨U,Set.mem_iUnion.mpr ⟨h,hx⟩⟩

omit [Finite V] in
lemma bag_mono {M : Finset (Set V)} (h : M ⊆ S) : bag M ⊆ bag S := by
  intro x hx
  obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hw,hx'⟩ := Set.mem_iUnion.mp hw
  exact sub_bag (h hw) hx'

lemma initial_collection (hg : Generated T r J F R) (ht : T.Connected)
    (hs : Slice H r Z Y) (hle : T ≤ H) : Collection T F Y (pieces T Y) := by
  refine ⟨bag_pieces T Y, blocks_pieces T Y, ?_⟩
  intro U hu
  obtain ⟨C,rfl⟩ := mem_pieces.mp hu
  have hb := hs.bounded hle (part_sub C)
  exact (hg _ _).mpr ⟨⟨hb,cost_pos ht (part_nonempty _) (hb.proper ht),rfl⟩,
    .inl (part_connected _)⟩

omit [Finite V] in
lemma bag_insert (U : Set V) (M : Finset (Set V)) :
    bag (insert U M) = U ∪ bag M := by
  rw [bag, Finset.set_biUnion_insert]; rfl

omit [Finite V] in
lemma bag_union (S M : Finset (Set V)) : bag (S ∪ M) = bag S ∪ bag M := by
  ext x
  simp only [bag,Set.mem_iUnion,Finset.mem_union,Set.mem_union]
  grind

omit [Finite V] in
lemma Blocks.replace {M : Finset (Set V)} (hs : Blocks T S) (hm : M ⊆ S) :
    Blocks T (insert (bag M) (S \ M)) := by
  have hh (W : Set V) (hw : W ∈ S \ M) : Apart T W (bag M) := by
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
    exact apart_bag fun X hx ↦ hs W hw X (hm hx) (fun e ↦ hn (e.symm ▸ hx))
  intro W hw X hx hn
  rcases mem_insert.mp hw with rfl | hw'
  · exact (hh X ((mem_insert.mp hx).resolve_left hn.symm)).symm
  rcases mem_insert.mp hx with rfl | hx'
  · exact hh _ hw'
  exact hs.mono sdiff_subset _ hw' _ hx' hn

lemma closed (hg : Generated T r J F R) (hs : Slice H r Z Y) (hle : T ≤ H) :
    Groups.Closed (Collection T F Y) (cost T) (overlap T R) J := by
  intro S hS U hu b M hm he rule
  let L := insert U M
  have hl : L ⊆ S := insert_subset hu hm
  have hnot : U ∉ M := fun e ↦ (he U e).1.1 rfl
  have hsub : bag L ⊆ Y := hS.1 ▸ bag_mono hl
  have hh : cost T (bag L) = cost T U + M.card * b := by
    rw [(hS.2.1.mono hl).cost_bag,show L = insert U M from rfl,sum_insert hnot,
      sum_congr (s₁ := M) rfl (g := fun _ ↦ b) (fun W hw ↦ (he W hw).2),
      sum_const, smul_eq_mul]
  have hp : 0 < cost T U := ((hg _ _).mp (hS.2.2 U hu)).1.2.1
  have hnew : bag L ∈ F (cost T (bag L)) := by
    refine (hg _ _).mpr ⟨⟨hs.bounded hle hsub,by omega,rfl⟩,
      .inr ⟨b,cost T U,M.card,rule,hh,U,hS.2.2 _ hu,M,rfl,?_,bag_insert _ _⟩⟩
    intro W hw
    rw [← (he W hw).2]
    exact ⟨hS.2.2 W (hm hw),(he W hw).1.2⟩
  have hne : bag L ∉ S \ L := by
    intro hn
    obtain ⟨hn,hnot⟩ := mem_sdiff.mp hn
    have hu' : U ≠ bag L := fun e ↦ hnot (e ▸ (show U ∈ L from mem_insert_self _ _))
    obtain ⟨⟨x,y⟩,hx,_⟩ := (Set.ncard_pos (s := boundary T U)).mp hp
    exact Set.disjoint_left.mp (hS.2.1 U hu _ hn hu').1 hx
      (sub_bag (show U ∈ L from mem_insert_self _ _) hx)
  refine ⟨bag L,hne,hh,?_,hS.2.1.replace hl,?_⟩
  · rw [bag_insert, ← bag_union, union_sdiff_of_subset hl, hS.1]
  · intro W hw
    rcases mem_insert.mp hw with rfl | hw'
    · exact hnew
    · exact hS.2.2 W (mem_sdiff.mp hw').1

/-- The good groups L have disjoint auxiliary sets. The total parameter
of all the discarded groups is at most 2/J times the original total. -/
theorem merge_slice (hg : Generated T r J F R) (ht : T.Connected)
    (hs : Slice H r Z Y) (hle : T ≤ H) :
    ∃ S L, Collection T F Y S ∧ L ⊆ S ∧
      (∀ U ∈ L, ∀ W ∈ L, U ≠ W → Disjoint (R (cost T U) U) (R (cost T W) W)) ∧
      J * ∑ U ∈ S \ L, cost T U ≤ 2 * cost T Y := by
  have hr (U : Set V) : ¬ overlap T R U U := fun e ↦ e.1 rfl
  have he (U W : Set V) (e : overlap T R U W) : overlap T R W U :=
    ⟨e.1.symm, by rw [Set.inter_comm]; exact e.2⟩
  have hp (S) (hh : Collection T F Y S) (U) (hu : U ∈ S) : 0 < cost T U :=
    ((hg _ _).mp (hh.2.2 _ hu)).1.2.1
  obtain ⟨S,L,hS,heq,hl,hd,hb⟩ := merge_prune (closed hg hs hle) hr he hp
    (initial_collection hg ht hs hle)
  refine ⟨S,L,hS,hl,fun U hu W hw hn ↦ Set.disjoint_left.mpr
    (fun x hx hy ↦ hd U hu W hw ⟨hn,x,hx,hy⟩),?_⟩
  rw [← (blocks_pieces T Y).cost_bag,bag_pieces] at hb heq
  have he' := congrArg (J * ·) (sum_sdiff hl (f := cost T))
  rw [mul_add,heq] at he'
  omega

end Chvatal.Cuts
