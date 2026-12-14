import Chvatal.MakeSwitch.LightPaths
import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted growth from the leaves

A sequence of target sizes controls the search. At each step we may discard
a specified number of heavy vertices. An expansion bound is needed only for
sets of the target size close to the given leaves. The total path cost is
bounded by the sum of the cutoffs, and the length by the number of steps.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω X Y F : Set V}

lemma mark_union_cost {w : V → ℝ} (hw : 0 ≤ w) (X Y : Set V) :
    dot w (mark (X ∪ Y)) ≤ dot w (mark X) + dot w (mark Y) := by
  rw [← dot_add_right]
  refine sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hw z)
  by_cases hx : z ∈ X <;> by_cases hy : z ∈ Y <;> simp [mark, hx, hy]

lemma mark_single_cost (w : V → ℝ) (x : V) : dot w (mark {x}) = w x := by
  classical
  simp [dot, mark]

/-- At most b vertices exceed the threshold c times the norm of the weights. -/
lemma heavy_bound (w : V → ℝ) {c : ℝ} (hc : 0 ≤ c) {b : ℕ} (hb : 1 ≤ b * c ^ 2) :
    {z | c * Real.sqrt (dot w w) < w z}.ncard ≤ b := by
  classical
  let t := Real.sqrt (dot w w)
  let U := {z | c * t < w z}
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ^ 2 = dot w w := Real.sq_sqrt (dot_self_nonneg _)
  change U.ncard ≤ b
  by_contra! h
  have hn : U.toFinset.Nonempty := by
    rw [Set.toFinset_nonempty]
    exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have he : (b : ℝ) ≤ U.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']
    exact_mod_cast h.le
  have hsum : (∑ _z ∈ U.toFinset, (c * t) ^ 2) < ∑ z ∈ U.toFinset, w z * w z := by
    refine sum_lt_sum_of_nonempty hn fun z hz ↦ ?_
    have hlt : c * t < w z := by simpa [U] using hz
    rw [← sq]
    exact pow_lt_pow_left₀ hlt (mul_nonneg hc ht) (by decide)
  have hu : (∑ z ∈ U.toFinset, w z * w z) ≤ dot w w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ mul_self_nonneg _
  rw [sum_const, nsmul_eq_mul, mul_pow, ht', ← mul_assoc] at hsum
  have hi := hb.trans (mul_le_mul_of_nonneg_right he (sq_nonneg c))
  exact (not_lt_of_ge (le_mul_of_one_le_left (dot_self_nonneg w) hi)) (hsum.trans_le hu)

/-- A vertex is near X if some walk from X has length at most r. -/
def Near (G : SimpleGraph V) (X : Set V) (r : ℕ) (z : V) : Prop :=
  ∃ x ∈ X, ∃ p : G.Walk x z, p.length ≤ r

/-- The closed neighborhood restricted to the allowed vertices. -/
def step (G : SimpleGraph V) (Ω U : Set V) : Set V :=
  {z | z ∈ Ω ∧ (z ∈ U ∨ ∃ u ∈ U, G.Adj u z)}

structure Growth where
  steps : ℕ
  size : ℕ → ℕ
  discard : ℕ → ℕ
  cutoff : ℕ → ℝ
  nonneg : ∀ i ≤ steps, 0 ≤ cutoff i
  tail : ∀ i ≤ steps, 1 ≤ (discard i : ℝ) * cutoff i ^ 2

namespace Growth

variable (B : Growth)

/-- Enough new vertices at the relevant sizes, after the fixed deletions
but before discarding the heavy vertices. -/
structure Expands (G : SimpleGraph V) (Ω X : Set V) : Prop where
  inside : X ⊆ Ω
  initial : B.size 0 + B.discard 0 ≤ X.ncard
  expand : ∀ i < B.steps, ∀ U ⊆ Ω, U.ncard = B.size i → (∀ u ∈ U, Near G X i u) →
    B.size (i + 1) + B.discard (i + 1) ≤ (step G Ω U).ncard

noncomputable def cost (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), B.cutoff j

def reached (G : SimpleGraph V) (Ω X : Set V) (w : V → ℝ) (i : ℕ) : Set V :=
  {z | ∃ x : X, ∃ p : G.Walk x.val z, p.length ≤ i ∧ (∀ y ∈ p.support, y ∈ Ω) ∧
    dot w (mark {y | y ∈ p.support}) ≤ B.cost i * Real.sqrt (dot w w)}

lemma reached_inside (w : V → ℝ) (i : ℕ) : B.reached G Ω X w i ⊆ Ω := by
  rintro z ⟨_, p, _, h, _⟩
  exact h z p.end_mem_support

lemma size_le (hg : B.Expands G Ω X) {w : V → ℝ} (hw : 0 ≤ w) {i : ℕ} (hi : i ≤ B.steps) :
    B.size i ≤ (B.reached G Ω X w i).ncard := by
  let t := Real.sqrt (dot w w)
  let bad (j) := {z | B.cutoff j * t < w z}
  have small (j) (hj : j ≤ B.steps) : (bad j).ncard ≤ B.discard j :=
    heavy_bound w (B.nonneg j hj) (B.tail j hj)
  have lose (U : Set V) (j) (hj : j ≤ B.steps) (hu : B.size j + B.discard j ≤ U.ncard)
      (hs : U \ bad j ⊆ B.reached G Ω X w j) : B.size j ≤ (B.reached G Ω X w j).ncard := by
    have := Set.ncard_le_ncard_sdiff_add_ncard U (bad j)
    have := small j hj
    have := Set.ncard_le_ncard hs
    omega
  induction i with
  | zero =>
    apply lose X 0 hi hg.initial
    rintro z ⟨hz, hbad⟩
    refine ⟨⟨z, hz⟩, Walk.nil, le_rfl, ?_, ?_⟩
    · simpa using hg.inside hz
    · have h : w z ≤ B.cutoff 0 * t := le_of_not_gt hbad
      simpa [cost, mark_single_cost, t] using h
  | succ i ih =>
    obtain ⟨U, hU, hsize⟩ := Set.exists_subset_card_eq (ih (by omega))
    have hu : U ⊆ Ω := hU.trans (B.reached_inside w i)
    have near : ∀ u ∈ U, Near G X i u := by
      intro u h
      obtain ⟨x, p, hl, _⟩ := hU h
      exact ⟨x.val, x.property, p, hl⟩
    apply lose (step G Ω U) (i + 1) hi (hg.expand i hi U hu hsize near)
    rintro z ⟨⟨hz, hold | ⟨u, hux, e⟩⟩, hz'⟩
    · obtain ⟨x, p, hl, hsub, hc⟩ := hU hold
      refine ⟨x, p, by omega, hsub, hc.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
      simp only [cost, sum_range_succ _ (i + 1)]
      exact le_add_of_nonneg_right (B.nonneg _ hi)
    · obtain ⟨x, p, hl, hsub, hc⟩ := hU hux
      refine ⟨x, p.concat e, by rw [Walk.length_concat]; omega, ?_, ?_⟩
      · intro y hy
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
        exact hy.elim (hsub y) (fun h ↦ h.symm ▸ hz)
      · have hu' : {y | y ∈ (p.concat e).support} = {y | y ∈ p.support} ∪ {z} := by
          ext; simp [or_comm]
        have hwt : w z ≤ B.cutoff (i + 1) * t := le_of_not_gt hz'
        rw [hu']
        refine (mark_union_cost hw _ _).trans ?_
        rw [mark_single_cost, show B.cost (i + 1) = B.cost i + B.cutoff (i + 1) from
          sum_range_succ B.cutoff (i + 1), add_mul]
        exact add_le_add hc hwt

/-- Two searches reaching more than half of Ω meet. The concatenated walk
is sufficient because the later construction removes repeated vertices. -/
theorem light_paths (hx : B.Expands G Ω X) (hy : B.Expands G Ω Y)
    (hΩ : Disjoint Ω F) (hbig : Ω.ncard < 2 * B.size B.steps) :
    LightPaths G X Y F (2 * B.steps) ((2 * B.cost B.steps) ^ 2) := by
  intro w hw
  let U := B.reached G Ω X w B.steps
  let W := B.reached G Ω Y w B.steps
  have hmeet : (U ∩ W).Nonempty := by
    by_contra hn
    have he := Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hn))
    have hu : B.size B.steps ≤ U.ncard := B.size_le hx hw le_rfl
    have hv : B.size B.steps ≤ W.ncard := B.size_le hy hw le_rfl
    have h : U ⊔ W ⊆ Ω := Set.union_subset (B.reached_inside w _) (B.reached_inside w _)
    have hle : (U ∪ W).ncard ≤ Ω.ncard := Set.ncard_le_ncard h
    omega
  obtain ⟨z, ⟨x, p, hl, hp, hw₁⟩, ⟨y, q, hl', hq, hw₂⟩⟩ := hmeet
  refine ⟨x, y, p.append q.reverse, ?_, ?_, ?_⟩
  · rw [Walk.length_append, Walk.length_reverse]
    omega
  · intro u hu
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hu
    exact Set.disjoint_left.mp hΩ (hu.elim (hp u) (hq u))
  · have he : {u | u ∈ (p.append q.reverse).support} =
        {u | u ∈ p.support} ∪ {u | u ∈ q.support} := by
      ext; simp [Walk.mem_support_append_iff]
    rw [he]
    have hsum := (mark_union_cost hw _ _).trans (add_le_add hw₁ hw₂)
    rw [← two_mul, ← mul_assoc] at hsum
    have hs := pow_le_pow_left₀ (dot_nonneg hw (mark_nonneg _)) hsum 2
    rwa [mul_pow, Real.sq_sqrt (dot_self_nonneg _)] at hs

end Growth

end Chvatal.MakeSwitch
