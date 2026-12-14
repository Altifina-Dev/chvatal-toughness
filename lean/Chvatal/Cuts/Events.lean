import Chvatal.Cuts.Tail
import Chvatal.Cuts.Stage

/-! # The cut events and their local lemma values -/

namespace Chvatal.Cuts

open Finset Join.Sample LocalLemma
open scoped Classical

variable {V : Type*} [DecidableEq V] {M : Finset (V × V)} {W : Tests V}
    {p : ℝ} {k b N : ℕ}

lemma support_card (hm : Matching M) : (support M).card = 2*M.card := by
  have he : support M = M.biUnion ends := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨e,he,mem_insert_of_mem (mem_singleton_self _)⟩
    · intro x hx
      obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
      exact ends_sub he hx
  have hc (e : V × V) (he : e ∈ M) : (ends e).card = 2 := by simp [ends,hm.1 e he]
  rw [he,card_biUnion hm.2,sum_congr rfl hc,sum_const,smul_eq_mul,mul_comm]

def scope (W : Tests V) (i : W) := support i.val

noncomputable def fee (p : ℝ) (W : Tests V) (i : W) :=
  Real.exp (-Join.Sample.rate p * (scope W i).card / 2)

lemma fees (hp : 0 < p) (h : Bundle k (Join.Sample.rate p / 4) W)
    (ht : Tail b k N (Join.Sample.rate p)) (v : V) :
    load (scope W) (fee p W) v ≤ 1/(b:ℝ)^N := by
  have he : fee p W = fun i : W ↦ Real.exp (-Join.Sample.rate p * i.val.card) := by
    funext i
    unfold fee scope
    rw [support_card (h.good _ i.property),Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    ring
  rw [he]
  refine (load_by_length (rate_pos hp) (scope W) (fun i ↦ i.val.card)
    (fun i ↦ h.long _ i.property) v ?_).trans ht.small
  intro r
  let S := (testsAt (scope W) v).filter (fun i ↦ i.val.card = r)
  have hs : S.image Subtype.val ⊆ {M ∈ W | v ∈ support M ∧ M.card = r} := by
    intro M hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2,hc⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  apply (Nat.cast_le.mpr hc).trans
  refine (h.freq _ _).trans (Real.exp_le_exp.mpr ?_)
  have := mul_nonneg (rate_pos hp).le (Nat.cast_nonneg (α := ℝ) r)
  linarith

variable [Fintype V]

def bad (p : ℝ) (W : Tests V) (i : W) := failure p i.val

structure Events (hp : 0 < p) (hp' : p ≤ 1) (b N : ℕ) (W : Tests V) : Prop where
  depends : ∀ i, Depends (bad p W i) (scope W i)
  probability : ∀ i, (coins V hp hp').law.prob (bad p W i) ≤
    Real.exp (-Join.Sample.rate p * (scope W i).card)
  half : ∀ i, fee p W i ≤ 1/2
  small : ∀ v, load (scope W) (fee p W) v ≤ 1/(b:ℝ)^N
  usable : 1/(b:ℝ)^N ≤ Join.Sample.rate p/8

theorem events (hp : 0 < p) (hp' : p ≤ 1) (h : Bundle k (Join.Sample.rate p / 4) W)
    (ht : Tail b k N (Join.Sample.rate p)) : Events hp hp' b N W := by
  refine ⟨fun _ ↦ failure_depends _ _,?_,?_,fees hp h ht,ht.usable⟩
  · intro i
    apply (failure_bound hp hp' (h.good _ i.property)).trans
    unfold light scope
    rw [support_card (h.good _ i.property),Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by congr 1; ring)
  · intro i
    unfold fee scope
    rw [support_card (h.good _ i.property),Nat.cast_mul,Nat.cast_ofNat]
    convert ht.half _ (h.long _ i.property) using 2
    ring

theorem Events.positive {hp : 0 < p} {hp' : p ≤ 1} (h : Events hp hp' b N W) :
    0 < (coins V hp hp').law.prob (avoid (bad p W) univ) := by
  apply (coins V hp hp').of_square_roots h.depends h.probability h.half
  intro v
  exact (h.small v).trans (h.usable.trans (by linarith [rate_pos hp]))

end Chvatal.Cuts
