import Chvatal.LocalHall.Restriction

/-! # A quota forest on a subset containing the target -/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Finset Rotations Strands
open scoped Classical

universe v

variable {V : Type v} [Fintype V] {D A : Set V} {H F P : SimpleGraph V} {d : V → ℕ}
    {f t M u : ℕ} {β γ : ℝ}

theorem restrict_quota (q : ShortQuota.{v} β γ t f u M)
    (tests : V → Finset V) (hf : F ≤ H) (hp : P ≤ H)
    (hmatch : ∀ x, (P.neighborSet x).ncard ≤ 1) (hmiss : ∀ x ∈ A, P.neighborSet x = ∅)
    (hd : ∀ x, 1 ≤ d x ∧ d x ≤ 2) (ha : ∀ x ∈ A, d x = 2)
    (hdp : ∀ x, (P.neighborSet x).Nonempty → d x = 2)
    (he : Expands H A t) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hs : ∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card)
    (h₁ : ∀ i, (tests i).card ≤ u) (h₂ : ∀ x, {i | x ∈ tests i}.ncard ≤ u)
    (hD : A ⊆ D) (hsup : ∀ x y, P.Adj x y → x ∈ D) :
    ∃ (N : Type v) (_ : Fintype N) (x : N → V) (W : SimpleGraph V),
      W ≤ H ∧ P ≤ W ∧ W.IsAcyclic ∧
      (∀ a ∈ D, (W.neighborSet a).ncard + ∑ n, hit a (x n) = d a) ∧
      (∀ a ∉ D, W.neighborSet a = ∅) ∧ (∀ n, x n ∈ D) ∧
      ∀ i, ({n | x n ∈ tests i}.ncard : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ) := by
  let S := univ.image (fun i => test D (tests i))
  have hm (x : D) (hx : x ∈ target D A) : ((P.induce D).neighborSet x) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hh : y.val ∈ P.neighborSet x.val := hy
    rw [hmiss _ hx] at hh
    exact hh
  have hc : ShortForest (H.induce D) (P.induce D) (fun v => d v.val) S u := by
    refine q (F := F.induce D) (A := target D A) S (fun _ _ h => hf h)
      (fun _ _ h => hp h) (fun x => (restrict_degree _).trans (hmatch _)) hm
      (fun x => hd _) (fun x hx => ha _ hx) ?_ (restrict_expansion he hD)
      (fun x => (restrict_degree _).trans (hdeg _))
      (fun x => (hl _).trans (Nat.cast_le.mpr (restrict_lower hD x)))
      (restrict_sparse hs) ?_ ?_
    · rintro x ⟨y,hy⟩
      exact hdp _ ⟨y.val,hy⟩
    · intro X hX
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      exact (test_size _ _).trans (h₁ i)
    · intro x
      exact (test_count tests h₂ x).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  obtain ⟨N,_,_,x,W,hw,hn,_⟩ := hc
  let e := Function.Embedding.subtype D
  refine ⟨N, inferInstance, fun n => (x n).val, W.map e, map_induced_le hw.sub,
    le_map_induced hw.prescribed hsup, map_acyclic e hw.acyclic, ?_,
    fun _ h => map_empty h, fun n => (x n).property, ?_⟩
  · intro a ha
    let v : D := ⟨a,ha⟩
    change ((W.map e).neighborSet (e v)).ncard + ∑ n, hit (e v) (e (x n)) = d (e v)
    rw [neighborSet_map, Set.ncard_image_of_injective _ e.injective]
    have hh (n) : hit (e v) (e (x n)) = hit v (x n) := by
      by_cases h : v = x n
      · rw [h, hit_self, hit_self]
      · rw [hit_zero h, hit_zero (e.injective.ne h)]
    simp_rw [hh]
    exact hw.degree v
  · intro i
    have hh := hn (test D (tests i)) (mem_image_of_mem _ (mem_univ i))
    simpa only [test_mem] using hh

end Chvatal.LocalHall
