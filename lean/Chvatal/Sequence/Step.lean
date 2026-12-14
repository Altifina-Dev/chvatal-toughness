import Chvatal.Sequence.Map
import Chvatal.Sequence.Parity
import Chvatal.Assembly.Sequence

/-! # Completing one block of the path cover -/

namespace Chvatal.Sequence

open SimpleGraph Strands Assembly
open scoped Classical

universe u

variable {V W : Type u} [Fintype V] [Fintype W]
    {G H : SimpleGraph V} {e : W ↪ V} {K : SimpleGraph W}
    {A B C : Set W} {rel : C → C → Prop} {E R : Set V}

noncomputable def contacts (H : SimpleGraph V) (e : W ↪ V) (K : SimpleGraph W)
    (C : Set W) := {x : C | (K.neighborSet x.val).ncard < demand H e x.val}

lemma level_degree (ht : ∀ x, Tip H (e x))
    (hp : ∀ x, demand H e x ≤ 2)
    (hk : LocalHall.Spaced (G.comap e ⊔ matching H e) (matching H e)
      (demand H e) C rel K) (x : W) :
    ((result H e K).neighborSet (e x)).ncard +
      (if x ∈ Subtype.val '' contacts H e K C then 1 else 0) = 2 := by
  have hw : ((fresh H e K).neighborSet x).ncard + ((matching H e).neighborSet x).ncard =
      (K.neighborSet x).ncard := by
    unfold fresh
    rw [neighborSet_sdiff]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ hk.prescribed h)
  have hc : x ∈ Subtype.val '' contacts H e K C ↔
      (K.neighborSet x).ncard < demand H e x := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro h
      exact ⟨⟨x,hk.ends _ h⟩,h,rfl⟩
  rw [result_degree]
  have h₁ := ht x
  unfold Tip at h₁
  obtain ⟨h₂,h₃⟩ := hk.degree x
  split
  · rename_i h
    have h₅ := hc.mp h
    have h₄ := hp x
    unfold demand at h₃ h₄ h₅
    omega
  · rename_i h
    have h₄ := mt hc.mpr h
    unfold demand at h₃ h₄
    omega

theorem step (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H)
    (hs : Within H R) (he : Set.range e ⊆ R)
    (hi : ∀ x, (H.neighborSet (e x)).ncard = if e x ∈ E then 1 else 0)
    (hf : Disjoint E (e '' (A ∪ B ∪ C))) (hev : Even (E ∩ Set.range e).ncard)
    (hb : BlockCover G e A B C rel) :
    ∃ (J : SimpleGraph V) (S : Set C), J ≤ G ∧ J.IsAcyclic ∧ Linear J ∧ Within J R ∧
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
  refine ⟨result H e K,contacts H e K C,sup_le h (fresh_sub hk.sub),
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

end Chvatal.Sequence
