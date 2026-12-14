import Chvatal.Join.Mixed
import Chvatal.Cuts.Power
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sampling the surviving edges of matchings

On each matching, taking the conjunction of the two vertex coins
gives a fresh family of independent Bernoulli variables of parameter
`p ^ 2`. This calculation allows arbitrary dependencies between
different matchings and between those matchings and ordinary lists.
-/

namespace Chvatal.Join.Sample

open Finset LocalLemma SimpleGraph
open scoped Classical

noncomputable section

universe u v w

variable {V : Type u} {I : Type v} {J : Type w} [DecidableEq V]
  {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {M : Finset (V × V)}

def ends (e : V × V) : Finset V := {e.1, e.2}

def support (M : Finset (V × V)) := M.image Prod.fst ∪ M.image Prod.snd

def Matching (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧ (↑M : Set (V × V)).PairwiseDisjoint ends

def retain (M : Finset (V × V)) (P : Finset V) := M.filter (fun e ↦ e.1 ∈ P ∧ e.2 ∈ P)

def coinEdge (u : V → Bool) (e : V × V) : Bool := u e.1 && u e.2

def edgeVec (M : Finset (V × V)) (u : V → Bool) (e : ↥M) := coinEdge u e.val

lemma support_size (M : Finset (V × V)) : (support M).card ≤ 2 * M.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma ends_sub {e : V × V} (he : e ∈ M) : ends e ⊆ support M := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_union_left _ (mem_image_of_mem _ he)
  · rw [mem_singleton.mp hx]
    exact mem_union_right _ (mem_image_of_mem _ he)

lemma depends_edge (e : V × V) (b : Bool) :
    Depends {u : V → Bool | coinEdge u e = b} (ends e) := by
  intro u v h
  simp only [Set.mem_ofPred_eq, coinEdge, h _ (show e.1 ∈ ends e by simp [ends]),
    h _ (show e.2 ∈ ends e by simp [ends])]

lemma edge_eq {e : V × V} {u v : V → Bool} (h : ∀ x ∈ ends e, u x = v x) :
    coinEdge u e = coinEdge v e := by
  unfold coinEdge
  rw [h _ (show e.1 ∈ ends e by simp [ends]), h _ (show e.2 ∈ ends e by simp [ends])]

variable [Fintype V]

lemma prob_edge (e : V × V) (ne : e.1 ≠ e.2) (b : Bool) :
    (coins V hp hp').law.prob {u | coinEdge u e = b} = if b then p ^ 2 else 1 - p ^ 2 := by
  have ht : (coins V hp hp').law.prob {u | coinEdge u e = true} = p ^ 2 := by
    have he : {u : V → Bool | coinEdge u e = true} =
        prescribed (ends e) (fun _ ↦ true) := by
      ext u
      simp [coinEdge, prescribed, ends]
    rw [he, ProductLaw.prob_prescribed]
    simp [coins, ends, ne, pow_two]
  cases b
  · have he : {u : V → Bool | coinEdge u e = false} =
        Set.univ \ {u : V → Bool | coinEdge u e = true} := by
      ext u
      simp
    rw [he, Law.split, Set.univ_inter, Law.univ, ht]
    rfl
  · exact ht

lemma edge_factor (hm : Matching M) (hp₂ : 0 < p^2) (hp₂' : p^2 ≤ 1) (v : ↥M → Bool) :
    (coins V hp hp').law.prob {u | edgeVec M u = v} =
      ∏ e, (coins ↥M hp₂ hp₂').mass e (v e) := by
  let E (A : Finset ↥M) := {u : V → Bool | ∀ e ∈ A, coinEdge u e.val = v e}
  have h (A : Finset ↥M) : (coins V hp hp').law.prob (E A) =
      ∏ e ∈ A, (coins ↥M hp₂ hp₂').mass e (v e) := by
    induction A using Finset.induction_on with
    | empty => simp [E, Law.univ]
    | @insert e A he ih =>
      have hs : Depends (E A) (A.biUnion (fun e ↦ ends e.val)) := by
        intro u w hw
        have h₀ (a) (ha : a ∈ A) := edge_eq (e := a.val) (u := u) (v := w)
          (fun x hx ↦ hw x (mem_biUnion.mpr ⟨a, ha, hx⟩))
        exact ⟨fun h a ha ↦ (h₀ a ha).symm.trans (h a ha),
          fun h a ha ↦ (h₀ a ha).trans (h a ha)⟩
      have hd : Disjoint (ends e.val) (A.biUnion (fun e ↦ ends e.val)) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hx'
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx'
        exact Finset.disjoint_left.mp (hm.2 e.property a.property
          (fun eq ↦ he (Subtype.ext eq ▸ ha))) hx hxa
      have heq : E (insert e A) = {u | coinEdge u e.val = v e} ∩ E A := by
        ext u
        simp only [E, Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_inter_iff]
      rw [heq, ProductLaw.independent _ (depends_edge _ _) hs hd, prob_edge hp hp' _
        (hm.1 e.val e.property), ih, Finset.prod_insert he]
      rfl
  have he : {u | edgeVec M u = v} = E univ := by
    ext u
    simp [E, funext_iff, edgeVec]
  rw [he, h]

lemma retain_eq (M : Finset (V × V)) (u : V → Bool) :
    (retain M (selected univ u)).card = (selected univ (edgeVec M u)).card := by
  rw [← card_image_of_injective (selected univ (edgeVec M u)) Subtype.val_injective]
  congr 1
  ext e
  simp [retain, selected, edgeVec, coinEdge]
  exact and_comm

def failure (p : ℝ) (M : Finset (V × V)) : Set (V → Bool) :=
  {u | ((retain M (selected univ u)).card : ℝ) < p ^ 2 / 2 * M.card}

lemma failure_depends (p : ℝ) (M : Finset (V × V)) : Depends (failure p M) (support M) := by
  intro u v h
  have he : edgeVec M u = edgeVec M v := funext (fun e ↦ edge_eq
    (fun x hx ↦ h x (ends_sub e.property hx)))
  simp only [failure, Set.mem_ofPred_eq, retain_eq, he]

lemma failure_bound (hm : Matching M) :
    (coins V hp hp').law.prob (failure p M) ≤ light p M.card := by
  have hp₂ : 0 < p ^ 2 := pow_pos hp _
  have hp₂' : p ^ 2 ≤ 1 := by nlinarith
  let D := coins ↥M hp₂ hp₂'
  let X := toss (univ : Finset ↥M)
  have he := D.lower_half X
    (fun _ _ ↦ by unfold X toss; split <;> norm_num)
    (fun _ _ ↦ by unfold X toss; split <;> norm_num)
  rw [← D.prob_preimage (edge_factor hp hp' hm hp₂ hp₂'), show D.mean X =
      p ^ 2 * M.card by simp [D, X, mean]] at he
  refine le_trans ((coins V hp hp').law.mono ?_) (he.trans (Real.exp_le_exp.mpr ?_))
  · intro u hu
    change (∑ e, toss univ e (edgeVec M u e)) ≤ _
    rw [total, ← retain_eq]
    change ((retain M _).card : ℝ) < _ at hu
    linarith
  · unfold rate
    linarith [mul_nonneg hp₂.le (Nat.cast_nonneg (α := ℝ) M.card)]

/-- The matching tests supplied by the leaves case of Section 3.4.
Only their supports, sizes and preservation implication are needed. -/
structure Bundle (ℓ : ℕ) (ζ : ℝ) (H : Finset (Finset (V × V))) : Prop where
  good : ∀ M ∈ H, Matching M
  long : ∀ M ∈ H, ℓ ≤ M.card
  freq : ∀ x r, ((H.filter (fun M ↦ x ∈ support M ∧ M.card = r)).card : ℝ) ≤
    Real.exp (ζ * r)

def Transfer (c : ℝ) : Prop :=
  ∀ (Δ k : ℕ) (θ ζ : ℝ), 0 < θ → θ ≤ 1 → 0 < ζ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G T : SimpleGraph V} {d : ℝ}, (d = 3/4 ∨ d = 1/2) →
      Power G d c → T ≤ G → T.IsTree → (∀ v, (T.neighborSet v).ncard ≤ Δ) →
      ∃ H : Finset (Finset (V × V)), Bundle k ζ H ∧
        ∀ A : Finset V, (∀ v ∉ A, (T.neighborSet v).ncard = 1) →
          (∀ M ∈ H, θ * M.card ≤ ((retain M A).card : ℝ)) →
          Power (G.induce (↑A : Set V)) (d - 1/4) c'

theorem cut_length (hp : 0 < p) (ℓ : ℕ) :
    ∃ k : ℕ, ℓ ≤ k ∧ ∀ r : ℕ, k ≤ r →
      2 * Real.exp (rate p / 4 * r) ≤ Real.exp (rate p * r / 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / rate p)
  refine ⟨max ℓ k, le_max_left _ _, ?_⟩
  intro r hr
  have hh := (div_le_iff₀ (rate_pos hp)).mp
    (hk.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hr)))
  have he : 2 ≤ Real.exp (rate p / 4 * r) := by
    linarith [Real.add_one_le_exp (rate p / 4 * r)]
  rw [show rate p * r / 2 = rate p / 4 * r + rate p / 4 * r by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

variable [Fintype I] [Fintype J] {ℓ k : ℕ} {S : I → Finset V} {n : I → ℕ}

theorem second (scale : Scale.{u,v,w} hp hp' ℓ) (h : Ordinary ℓ S n)
    (hk : ℓ ≤ k) (hcut : ∀ r : ℕ, k ≤ r →
      2 * Real.exp (rate p / 4 * r) ≤ Real.exp (rate p * r / 2))
    (M : J → Finset (V × V)) (hm : ∀ j, Matching (M j)) (hlen : ∀ j, k ≤ (M j).card)
    (hfreq : ∀ x r, ((tests (fun j ↦ support (M j)) (fun j ↦ (M j).card) x r).card : ℝ) ≤
      Real.exp (rate p / 4 * r)) :
    ∃ P : Finset V, Balanced p S n P ∧ ∀ j, p ^ 2 / 2 * (M j).card ≤ ((retain (M j) P).card : ℝ) := by
  let A := fun j ↦ support (M j)
  let m := fun j ↦ (M j).card
  have hf : ∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate p * r / 2) := by
    intro x r
    by_cases hz : (tests A m x r).Nonempty
    · obtain ⟨j, hj⟩ := hz
      have hkr : k ≤ r := (hlen j).trans_eq (mem_filter.mp hj).2
      exact (mul_le_mul_of_nonneg_left (hfreq x r) (by norm_num)).trans (hcut r hkr)
    · rw [not_nonempty_iff_eq_empty.mp hz]
      simpa using (Real.exp_pos (rate p * r / 2)).le
  obtain ⟨u, hu, hrest⟩ := scale.choose h (fun j ↦ failure p (M j)) A m
    (fun j ↦ failure_depends _ _) (fun j ↦ hk.trans (hlen j)) (fun j ↦ support_size _)
    (fun j ↦ failure_bound hp hp' (hm j)) hf
  exact ⟨_, hu, fun j ↦ le_of_not_gt (hrest j)⟩

end

end Chvatal.Join.Sample
