import Chvatal.Sequence

/-!
# Keeping the outside paths when processing the cores

For the prescribed edge, the union of the initial paths must be
a subgraph of the final forest. In each block the compressed
matching is used only to decide which new edges can be inserted.
The old paths themselves stay in the graph throughout.
-/

namespace Chvatal.Sequence

open SimpleGraph SwitchPath Strands Assembly
open scoped Classical

universe u

section

variable {V : Type*} {G : SimpleGraph V}

theorem start_with_paths [Fintype V] {R Y : Set V} {Q : Set (SwitchPath G)}
    (h : Modules.Cover G (R \ Y) (Access.pairedEnds Q) Q) (hy : Y ⊆ R)
    (he : Access.pairedEnds Q ⊆ Y) :
    ∃ H : SimpleGraph V, (∀ p ∈ Q, p.graph ≤ H) ∧ H ≤ G ∧ H.IsAcyclic ∧ Strands.Linear H ∧ Within H R ∧
      (∀ x ∈ R \ Y, (H.neighborSet x).ncard = 2) ∧
      (∀ x ∈ Y, (H.neighborSet x).ncard = if x ∈ Access.pairedEnds Q then 1 else 0) := by
  let P : ↥Q → SwitchPath G := Subtype.val
  let H := unionGraph P
  have sep : Separated P := fun i j hij =>
    h.paired.disjoint i.property j.property (fun e => hij (Subtype.ext e))
  have hl : Linear H := by
    intro x
    by_cases hu : ∃ i, x ∈ (P i).vertices
    · by_cases hv : ∃ i, x ∈ (P i).ends
      · exact (sep.degree_end hv).trans_le (by decide)
      · exact (sep.degree_internal hu hv).le
    · exact (degree_outside hu).trans_le (Nat.zero_le _)
  have ha : H.IsAcyclic := by
    refine acyclic_of_tips hl ?_
    intro x y e
    obtain ⟨i,hi⟩ := iSup_adj.mp e
    have hs : (P i).src ∈ (P i).ends := .inl rfl
    exact ⟨(P i).src,(sep.degree_end ⟨i,hs⟩).le,
      (P i).reaches (le_unionGraph P i) ((P i).vertex_of_adj hi) ((P i).ends_subset hs)⟩
  refine ⟨H, fun p hp ↦ le_unionGraph P ⟨p,hp⟩, unionGraph_le P, ha, hl, ?_, ?_, ?_⟩
  · intro x y e
    obtain ⟨i,hi⟩ := iSup_adj.mp e
    by_cases hx : x ∈ (P i).ends
    · exact hy (he ⟨_,i.property,hx⟩)
    · exact ((h.internal x).mp ⟨_,i.property,(P i).vertex_of_adj hi,hx⟩).1
  · intro x hx
    obtain ⟨p,hp,hx',_⟩ := (h.internal x).mpr hx
    refine sep.degree_internal ⟨⟨p,hp⟩,hx'⟩ ?_
    rintro ⟨i,hi⟩
    exact hx.2 (he ⟨_,i.property,hi⟩)
  · intro x hx
    split
    · next hu =>
      obtain ⟨p,hp,he⟩ := hu
      exact sep.degree_end ⟨⟨p,hp⟩,he⟩
    · next hu =>
      apply degree_outside (P := P)
      rintro ⟨i,hi⟩
      exact ((h.internal x).mp ⟨_,i.property,hi,fun he => hu ⟨_,i.property,he⟩⟩).2 hx

end

section

variable {V W : Type u} [Fintype V] [Fintype W]
    {G H : SimpleGraph V} {e : W ↪ V}
    {A B C : Set W} {rel : C → C → Prop} {E R : Set V}

theorem extend_step (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H)
    (hs : Within H R) (he : Set.range e ⊆ R)
    (hi : ∀ x, (H.neighborSet (e x)).ncard = if e x ∈ E then 1 else 0)
    (hf : Disjoint E (e '' (A ∪ B ∪ C))) (hev : Even (E ∩ Set.range e).ncard)
    (hb : BlockCover G e A B C rel) :
    ∃ (J : SimpleGraph V) (S : Set C), H ≤ J ∧ J ≤ G ∧ J.IsAcyclic ∧ Linear J ∧ Within J R ∧
      (∀ x ∉ Set.range e, J.neighborSet x = H.neighborSet x) ∧
      (∀ x, (J.neighborSet (e x)).ncard + (if x ∈ Subtype.val '' S then 1 else 0) = 2) ∧
      Even S.ncard ∧ S.Pairwise (fun x y ↦ ¬ rel x y) := by
  have ht (x : W) : Tip H (e x) := by
    unfold Tip
    rw [hi]
    split <;> omega
  have hz (x : W) (hx : x ∈ A ∪ B ∪ C) : (H.neighborSet (e x)).ncard = 0 := by
    rw [hi,ite_eq_right (fun h ↦ Set.disjoint_left.mp hf h ⟨_,hx,rfl⟩)]
  have hp := prescription hd ht hz
  obtain ⟨K,hk⟩ := hb _ _ hp
  have hdeg := level_degree ht (fun x ↦ (hp.degree x).2) hk
  refine ⟨result H e K,contacts H e K C,le_sup_left,sup_le h (fresh_sub hk.sub),
    result_acyclic ha hk.acyclic hk.prescribed,?_,?_,fun _ hn ↦ result_elsewhere hn,
    hdeg,parity hev hi result_degree hdeg,?_⟩
  · intro v
    by_cases hr : v ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hr
      have := hdeg x
      omega
    · rw [result_elsewhere hr]
      exact hd _
  · intro x y he'
    exact he'.elim (fun h ↦ hs h) (fun h ↦ he (within_map _ _ h))
  · exact fun a ha b hb hn ↦ hk.apart a b hn ha hb

end

variable {V I : Type u} [Fintype V] {W : I → Type u} [∀ i, Fintype (W i)]
    {G H : SimpleGraph V} {R E : Set V}
    {e : ∀ i, W i ↪ V} {A B C : ∀ i, Set (W i)}
    {rel : ∀ i, C i → C i → Prop}

lemma extend_stages (hdis : Pairwise (fun i j ↦ Disjoint (Set.range (e i)) (Set.range (e j))))
    (hs : ∀ i, Set.range (e i) ⊆ R)
    (hf : ∀ i, Disjoint E (e i '' (A i ∪ B i ∪ C i)))
    (hev : ∀ i, Even (E ∩ Set.range (e i)).ncard)
    (hb : ∀ i, BlockCover G (e i) (A i) (B i) (C i) (rel i))
    (h : Stage G R E e C rel ∅ H) (D : Finset I) :
    ∃ K, H ≤ K ∧ Stage G R E e C rel D K := by
  induction D using Finset.induction_on with
  | empty => exact ⟨_,le_rfl,h⟩
  | @insert i D hi ih =>
    obtain ⟨F,hF,hw⟩ := ih
    obtain ⟨K,S,hFK,hk,ha,hl,hR,ho,hd,he,hp⟩ := extend_step hw.sub hw.acyclic hw.linear
      hw.support (hs i) (hw.waiting i hi) (hf i) (hev i) (hb i)
    have hh (j : I) (hn : j ≠ i) (x : W j) : K.neighborSet (e j x) = F.neighborSet (e j x) :=
      ho _ (Set.disjoint_left.mp (hdis hn) ⟨x,rfl⟩)
    refine ⟨K,hF.trans hFK,hk,ha,hl,hR,?_,?_,?_⟩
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

namespace Chvatal.V49

open SimpleGraph Sequence Assembly
open scoped Classical

universe u

def ExtendCover : Prop :=
  ∀ {V I : Type u} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {R : Set V} {Q : Set (SwitchPath G)} {W : I → Type u} [∀ i, Fintype (W i)]
    (e : ∀ i, W i ↪ V) (A B C : ∀ i, Set (W i)) (rel : ∀ i, C i → C i → Prop),
    Pairwise (fun i j ↦ Disjoint (Set.range (e i)) (Set.range (e j))) →
    (∀ i, Set.range (e i) ⊆ R) →
    Modules.Cover G (R \ (⋃ i, Set.range (e i))) (Access.pairedEnds Q) Q →
    Access.pairedEnds Q ⊆ ⋃ i, Set.range (e i) →
    (∀ i, Disjoint (Access.pairedEnds Q) (e i '' (A i ∪ B i ∪ C i))) →
    (∀ i, Even ((Access.pairedEnds Q ∩ Set.range (e i)).ncard)) →
    (∀ i, BlockCover G (e i) (A i) (B i) (C i) (rel i)) →
      ∃ (H : SimpleGraph V) (T : ∀ i, Set (C i)), (∀ p ∈ Q, p.graph ≤ H) ∧ Strands.Original G R H ∧
        Strands.tips H R = ⋃ i, e i '' (Subtype.val '' T i) ∧
        ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ rel i x y

theorem extend_cover : ExtendCover.{u} := by
  intro V I _ _ G R Q W _ e A B C rel hdis hs hQ he hf hev hb
  obtain ⟨H,hkeep,h,ha,hl,hr,ho,hx⟩ := start_with_paths hQ (Set.iUnion_subset hs) he
  have h₀ : Stage G R (Access.pairedEnds Q) e C rel ∅ H := by
    refine ⟨h,ha,hl,hr,ho,?_,?_⟩
    · exact fun i _ x ↦ hx _ (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)
    · simp
  obtain ⟨K,hk,hK⟩ := extend_stages hdis hs hf hev hb h₀ Finset.univ
  obtain ⟨T,ht⟩ := hK.finish hs
  exact ⟨K,T,fun p hp ↦ (hkeep p hp).trans hk,ht⟩

end Chvatal.V49
