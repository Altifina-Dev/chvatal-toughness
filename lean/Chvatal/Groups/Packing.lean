import Chvatal.Groups.Prepare

/-! # Applying the merging rule inside an independent set -/

namespace Chvatal.Groups

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {T : ℕ}
    {F : Family V} {R : Lists V} {I : Set V}

def cross (R : Lists V) (D E : Set V) :=
  D ≠ E ∧ (R D.ncard D ∩ R E.ncard E).Nonempty

def Packing (F : Family V) (I : Set V) (S : Finset (Set V)) :=
  (∀ U ∈ S, U ⊆ I ∧ 0 < U.ncard ∧ U ∈ F U.ncard) ∧
    ∀ U ∈ S, ∀ W ∈ S, U ≠ W → Disjoint U W

lemma original (p : Prepared G T F R) (I : Set V) :
    ∃ S, Packing F I S ∧ ∑ U ∈ S, U.ncard = I.ncard := by
  let S := I.toFinite.toFinset.image (fun v ↦ ({v} : Set V))
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    simp only [Set.ncard_singleton]
    exact ⟨Set.singleton_subset_iff.mpr (by simpa using hv), by decide,
      (p.mem 1 _).mpr ⟨⟨Set.ncard_singleton _,G.isIndepSet_iff.mpr (by simp)⟩,.inl rfl⟩⟩
  · intro U hu W hw hne
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hw
    exact Set.disjoint_singleton.mpr (fun e ↦ hne (e ▸ rfl))
  · unfold S
    rw [sum_image (by intro x _ y _ h; simpa using h)]
    simp only [Set.ncard_singleton, sum_const, smul_eq_mul, mul_one]
    exact (Set.ncard_eq_toFinset_card I I.toFinite).symm

lemma union_size (M : Finset (Set V))
    (h : ∀ U ∈ M, ∀ W ∈ M, U ≠ W → Disjoint U W) :
    (⋃ W ∈ M, W).ncard = ∑ W ∈ M, W.ncard := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert D M hd ih =>
    have he : Disjoint D (⋃ W ∈ M, W) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hw,hx'⟩ := Set.mem_iUnion.mp hw
      exact Set.disjoint_left.mp (h D (mem_insert_self _ _) W (mem_insert_of_mem hw)
        (fun e ↦ hd (e.symm ▸ hw))) hx hx'
    rw [sum_insert hd, Finset.set_biUnion_insert, Set.ncard_union_eq he]
    exact congrArg (D.ncard + ·) (ih (fun U hu W hw ↦ h U (mem_insert_of_mem hu)
      W (mem_insert_of_mem hw)))

lemma packing_closed (p : Prepared G T F R) (hi : G.IsIndepSet I) :
    Closed (Packing F I) Set.ncard (cross R) 100 := by
  intro S hs U hu b M hm he rule
  let D := glue U M
  have he' : ∀ W ∈ M, W.ncard = b := fun W hw ↦ (he W hw).2
  have hw : ∀ W ∈ M, Disjoint U W :=
    fun W hW ↦ hs.2 U hu W (hm hW) (he W hW).1.1
  have hd : D.ncard = U.ncard + M.card * b := by
    have hh : Disjoint U (⋃ W ∈ M, W) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨W,hW⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hW,hx'⟩ := Set.mem_iUnion.mp hW
      exact Set.disjoint_left.mp (hw W hW) hx hx'
    unfold D glue
    rw [Set.ncard_union_eq hh, union_size M (fun W hW X hX ↦ hs.2 W (hm hW) X (hm hX)),
      sum_congr rfl (g := fun _ ↦ b) he', sum_const, smul_eq_mul]
  have hds : D ⊆ I := by
    rintro x (hx|hx)
    · exact (hs.1 _ hu).1 hx
    obtain ⟨W,hW⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hW,hx'⟩ := Set.mem_iUnion.mp hW
    exact (hs.1 _ (hm hW)).1 hx'
  have hdp : 0 < D.ncard := (hs.1 _ hu).2.1.trans_le (by rw [hd]; omega)
  have hdf : D ∈ F D.ncard := by
    refine (p.mem _ _).mpr ⟨⟨rfl, G.isIndepSet_iff.mpr
      ((G.isIndepSet_iff.mp hi).mono hds)⟩, .inr ⟨b, U.ncard, M.card, rule, hd,
        U, (hs.1 _ hu).2.2, M, rfl, ?_, rfl⟩⟩
    intro W hW
    rw [← he' W hW]
    exact ⟨(hs.1 _ (hm hW)).2.2,(he W hW).1.2⟩
  have hdw (W : Set V) (hW : W ∈ S \ insert U M) : Disjoint D W := by
    obtain ⟨hw',hn⟩ := mem_sdiff.mp hW
    refine Set.disjoint_left.mpr ?_
    rintro x (hx|hx) h'
    · exact Set.disjoint_left.mp (hs.2 _ hu _ hw'
        (fun e ↦ hn (mem_insert.mpr (.inl e.symm)))) hx h'
    obtain ⟨X,hX⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hX,hx'⟩ := Set.mem_iUnion.mp hX
    exact Set.disjoint_left.mp (hs.2 _ (hm hX) _ hw'
      (fun e ↦ hn (mem_insert.mpr (.inr (e ▸ hX))))) hx' h'
  refine ⟨D,?_,hd,?_,?_⟩
  · intro hn
    obtain ⟨x,hx⟩ := (Set.ncard_pos (s := D)).mp hdp
    exact Set.disjoint_left.mp (hdw _ hn) hx hx
  · intro W hW
    rcases mem_insert.mp hW with rfl | hw'
    · exact ⟨hds,hdp,hdf⟩
    · exact hs.1 _ (mem_sdiff.mp hw').1
  · intro W hW X hX hn
    rcases mem_insert.mp hW with rfl | hw'
    · exact hdw _ ((mem_insert.mp hX).resolve_left hn.symm)
    rcases mem_insert.mp hX with rfl | hx'
    · exact (hdw _ hw').symm
    · exact hs.2 _ (mem_sdiff.mp hw').1 _ (mem_sdiff.mp hx').1 hn

end Chvatal.Groups
