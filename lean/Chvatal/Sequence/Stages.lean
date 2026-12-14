import Chvatal.Sequence.Step

/-!
# Processing the blocks in any order

The forest changes only inside the current block. The degree formula
on every processed or unprocessed block therefore survives unchanged.
-/

namespace Chvatal.Sequence

open SimpleGraph Strands Assembly
open scoped Classical

universe u

variable {V I : Type u} [Fintype V] {W : I → Type u} [∀ i, Fintype (W i)]
    {G H : SimpleGraph V} {R E : Set V}
    {e : ∀ i, W i ↪ V} {A B C : ∀ i, Set (W i)}
    {rel : ∀ i, C i → C i → Prop}

structure Stage (G : SimpleGraph V) (R E : Set V) (e : ∀ i, W i ↪ V)
    (C : ∀ i, Set (W i)) (rel : ∀ i, C i → C i → Prop)
    (D : Finset I) (H : SimpleGraph V) : Prop where
  sub : H ≤ G
  acyclic : H.IsAcyclic
  linear : Linear H
  support : Within H R
  old : ∀ x ∈ R \ (⋃ i, Set.range (e i)), (H.neighborSet x).ncard = 2
  waiting : ∀ i ∉ D, ∀ x, (H.neighborSet (e i x)).ncard =
    if e i x ∈ E then 1 else 0
  ready : ∀ i ∈ D, ∃ S : Set (C i), Even S.ncard ∧
    S.Pairwise (fun x y ↦ ¬ rel i x y) ∧
    ∀ x, (H.neighborSet (e i x)).ncard + (if x ∈ Subtype.val '' S then 1 else 0) = 2

lemma stages (hdis : Pairwise (fun i j ↦ Disjoint (Set.range (e i)) (Set.range (e j))))
    (hs : ∀ i, Set.range (e i) ⊆ R)
    (hf : ∀ i, Disjoint E (e i '' (A i ∪ B i ∪ C i)))
    (hev : ∀ i, Even (E ∩ Set.range (e i)).ncard)
    (hb : ∀ i, BlockCover G (e i) (A i) (B i) (C i) (rel i))
    (h : Stage G R E e C rel ∅ H) (D : Finset I) :
    ∃ K, Stage G R E e C rel D K := by
  induction D using Finset.induction_on with
  | empty => exact ⟨_,h⟩
  | @insert i D hi ih =>
    obtain ⟨F,hw⟩ := ih
    obtain ⟨K,S,hk,ha,hl,hR,ho,hd,he,hp⟩ := step hw.sub hw.acyclic hw.linear
      hw.support (hs i) (hw.waiting i hi) (hf i) (hev i) (hb i)
    have hh (j : I) (hn : j ≠ i) (x : W j) : K.neighborSet (e j x) = F.neighborSet (e j x) :=
      ho _ (Set.disjoint_left.mp (hdis hn) ⟨x,rfl⟩)
    refine ⟨K,hk,ha,hl,hR,?_,?_,?_⟩
    · intro x hx
      rw [ho x (fun hr ↦ hx.2 (Set.mem_iUnion.mpr ⟨i,hr⟩))]
      exact hw.old _ hx
    · intro j hj x
      obtain ⟨hn,ht⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      rw [hh j hn x]
      exact hw.waiting j ht x
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨S,he,hp,hd⟩
      obtain ⟨Z,hz,he',hc⟩ := hw.ready j hj
      refine ⟨Z,hz,he',fun x ↦ ?_⟩
      rw [hh j (fun h ↦ hi (h ▸ hj)) x]
      exact hc x

end Chvatal.Sequence
