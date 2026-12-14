import Chvatal.MakeSwitch.Volume

/-!
# Bounded use in rounds

A forbidden set W makes at most M times its size many requests impossible.
In each round maximize the subset served at capacity 2MB, where B bounds
the size of each selection. Any unserved request is blocked by the vertices
at capacity. At least half the requests are therefore served each round.
-/

namespace Chvatal.Access

open Finset
open scoped Classical

variable {V I : Type*} {D : I → Type*} (P : ∀ i, D i → Set V)

/-- Requests within U whose chosen sets contain x. -/
def users (U : Set I) (f : ∀ i, D i) (x : V) : Set I := {i | i ∈ U ∧ x ∈ P i (f i)}

def blocked (W : Set V) : Set I := {i | ¬ ∃ c, Disjoint (P i c) W}

variable [Fintype I] [Fintype V] {M B : ℕ}

lemma incidence (U : Set I) (f : ∀ i, D i) :
    (∑ x : V, (users P U f x).ncard) = ∑ i ∈ U.toFinset, (P i (f i)).ncard := by
  calc
    _ = ∑ x : V, ∑ i ∈ U.toFinset, if x ∈ P i (f i) then 1 else 0 := by
      refine sum_congr rfl fun x _ ↦ ?_
      have he : U.toFinset.filter (fun i ↦ x ∈ P i (f i)) = (users P U f x).toFinset := by
        ext i
        rw [mem_filter, Set.mem_toFinset, Set.mem_toFinset]
        rfl
      rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have he : univ.filter (fun x ↦ x ∈ P i (f i)) = (P i (f i)).toFinset := by ext; simp
      rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']

lemma saturation_bound (hB : 0 < B) (small : ∀ i c, (P i c).ncard ≤ B)
    (U : Set I) (f : ∀ i, D i) (W : Set V)
    (sat : ∀ x ∈ W, 2 * M * B ≤ (users P U f x).ncard) :
    2 * (M * W.ncard) ≤ U.ncard := by
  apply Nat.le_of_mul_le_mul_right _ hB
  calc
    _ = ∑ _x ∈ W.toFinset, 2 * M * B := by rw [sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']; ring
    _ ≤ ∑ x ∈ W.toFinset, (users P U f x).ncard :=
      sum_le_sum fun x hx ↦ sat x (Set.mem_toFinset.mp hx)
    _ ≤ ∑ x : V, (users P U f x).ncard :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    _ = _ := incidence P U f
    _ ≤ _ := by
      rw [Set.ncard_eq_toFinset_card', ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun i _ ↦ small i _

omit [Fintype V] in
lemma add_request {U : Set I} {f : ∀ i, D i} {k : ℕ}
    (cap : ∀ x, (users P U f x).ncard ≤ k) (i : I) (c : D i)
    (free : Disjoint (P i c) {x | k ≤ (users P U f x).ncard}) :
    ∀ x, (users P (insert i U) (Function.update f i c) x).ncard ≤ k := by
  intro x
  let T := users P (insert i U) (Function.update f i c) x
  have hold (j) (hj : j ∈ T) (hne : j ≠ i) : j ∈ users P U f x := by
    have hc := hj.2
    rw [Function.update_of_ne hne] at hc
    exact ⟨(Set.mem_insert_iff.mp hj.1).resolve_left hne, hc⟩
  by_cases hx : x ∈ P i c
  · have hs : T ⊆ insert i (users P U f x) := by
      intro j hj
      by_cases he : j = i
      · exact .inl he
      · exact .inr (hold j hj he)
    have hlt : (users P U f x).ncard < k :=
      lt_of_not_ge (Set.disjoint_left.mp free hx)
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le _ _).trans hlt)
  · have hs : T ⊆ users P U f x := by
      intro j hj
      refine hold j hj ?_
      rintro rfl
      have hc := hj.2
      rw [Function.update_self] at hc
      exact hx hc
    exact (Set.ncard_le_ncard hs).trans (cap x)

lemma half_round (hB : 0 < B) (small : ∀ i c, (P i c).ncard ≤ B)
    (avoid : ∀ W, (blocked P W).ncard ≤ M * W.ncard)
    (f₀ : ∀ i, D i) (U : Set I) :
    ∃ T ⊆ U, ∃ f : ∀ i, D i, 2 * (U \ T).ncard ≤ U.ncard ∧
      ∀ x, (users P T f x).ncard ≤ 2 * M * B := by
  let feasible (T : Set I) :=
    T ⊆ U ∧ ∃ f : ∀ i, D i, ∀ x, (users P T f x).ncard ≤ 2 * M * B
  have hempty : feasible ∅ := ⟨Set.empty_subset _, f₀, by simp [users]⟩
  obtain ⟨T, ⟨hT, f, hcap⟩, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {T | feasible T}) ⟨_, hempty⟩
  let W := {x | 2 * M * B ≤ (users P T f x).ncard}
  have hs : U \ T ⊆ blocked P W := by
    rintro i ⟨hi, hn⟩ ⟨c, hc⟩
    have he : feasible (insert i T) :=
      ⟨Set.insert_subset hi hT, _, add_request P hcap i c hc⟩
    exact hn ((hmax he (Set.subset_insert _ _)) (Set.mem_insert _ _))
  have hsat := saturation_bound P hB small T f W (fun _ hx ↦ hx)
  have he := (Set.ncard_le_ncard hs).trans (avoid W)
  refine ⟨T, hT, f, ?_, hcap⟩
  exact (Nat.mul_le_mul_left 2 he).trans (hsat.trans (Set.ncard_le_ncard hT))

theorem rounds (hB : 0 < B) (small : ∀ i c, (P i c).ncard ≤ B)
    (avoid : ∀ W, (blocked P W).ncard ≤ M * W.ncard)
    (n : ℕ) (U : Set I) (hu : U.ncard < 2 ^ n) :
    ∃ f : ∀ i, D i, ∀ x, (users P U f x).ncard ≤ n * (2 * M * B) := by
  have he : blocked P ∅ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero (by
    simpa using avoid ∅))
  have hf (i) : ∃ c, Disjoint (P i c) ∅ := by
    by_contra hn
    exact Set.notMem_empty i (he ▸ (show i ∈ blocked P ∅ from hn))
  choose f₀ _ using hf
  induction n generalizing U with
  | zero =>
    have h : U = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    exact ⟨f₀, by simp [h, users]⟩
  | succ n ih =>
    obtain ⟨T, _, f, hhalf, hcap⟩ := half_round P hB small avoid f₀ U
    rw [pow_succ] at hu
    obtain ⟨g, hg⟩ := ih (U \ T) (by omega)
    let k (i) := if i ∈ T then f i else g i
    refine ⟨k, fun x ↦ ?_⟩
    have hs : users P U k x ⊆ users P (U \ T) g x ∪ users P T f x := by
      rintro i ⟨hi, hx⟩
      by_cases ht : i ∈ T
      · exact .inr ⟨ht, by simpa [k, ht] using hx⟩
      · exact .inl ⟨⟨hi, ht⟩, by simpa [k, ht] using hx⟩
    rw [Nat.succ_mul]
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (hg x) (hcap x)))

end Chvatal.Access
