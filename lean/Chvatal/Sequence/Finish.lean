import Chvatal.Sequence.Stages

/-! # The completed blocks give all the tips of the resulting forest -/

namespace Chvatal.Sequence

open SimpleGraph Strands Assembly
open scoped Classical

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {W : I → Type u}
    {G H : SimpleGraph V} {R E : Set V}
    {e : ∀ i, W i ↪ V} {C : ∀ i, Set (W i)}
    {rel : ∀ i, C i → C i → Prop}

theorem Stage.finish (h : Stage G R E e C rel Finset.univ H)
    (hs : ∀ i, Set.range (e i) ⊆ R) :
    ∃ T : ∀ i, Set (C i), Original G R H ∧
      tips H R = ⋃ i, e i '' (Subtype.val '' T i) ∧
      ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ rel i x y := by
  choose T hT hp hd using fun i ↦ h.ready i (Finset.mem_univ _)
  have he (v : V) (hv : v ∈ R) :
      1 ≤ (H.neighborSet v).ncard ∧ ((H.neighborSet v).ncard ≤ 1 →
        v ∈ ⋃ i, e i '' (Subtype.val '' T i)) := by
    by_cases hn : v ∈ ⋃ i, Set.range (e i)
    · obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp hn
      have hh := hd i x
      split at hh
      · rename_i ht
        exact ⟨by omega,fun _ ↦ Set.mem_iUnion.mpr ⟨i,x,ht,rfl⟩⟩
      · omega
    · have hh := h.old v ⟨hv,hn⟩
      omega
  refine ⟨T,⟨h.sub,fun _ _ h' ↦ h.support h',h.acyclic,h.linear,?_⟩,?_,
    fun i ↦ ⟨hT i,hp i⟩⟩
  · intro v hv
    exact (Set.ncard_pos (Set.toFinite _)).mp (he v hv).1
  · ext v
    refine ⟨fun hv ↦ (he v hv.1).2 hv.2,?_⟩
    intro hv
    obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hv
    have hh := hd i x
    rw [ite_eq_left hx] at hh
    exact ⟨hs i ⟨x,rfl⟩,by omega⟩

end Chvatal.Sequence
