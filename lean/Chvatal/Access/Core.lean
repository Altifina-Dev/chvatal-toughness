import Chvatal.MakeSwitch.Volume

/-!
# Surviving a forbidden set in a patch

Maximizing twice the denominator times the volume minus the degree
threshold times the order gives the degree bound by deleting one
vertex. Comparing with the whole available set controls how many
vertices were lost. Counting the edges into those lost vertices
bounds the number of possible starts that cannot reach the survivor.
-/

namespace Chvatal.Access

open SimpleGraph MakeSwitch Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S W Y : Set V} {d t : ℕ}

lemma arcs_le (hi : ∀ x, (G.neighborSet x).ncard ≤ t) (X Y : Set V) :
    arcs G X Y ≤ t * Y.ncard := by
  rw [arcs_symm, Set.ncard_eq_toFinset_card', mul_comm t, ← smul_eq_mul, ← sum_const]
  unfold arcs
  exact sum_le_sum fun z _ ↦ le_trans (Set.ncard_le_ncard Set.inter_subset_left) (hi z)

lemma arcs_lower (lo : ∀ x, t ≤ d * (G.neighborSet x ∩ S).ncard) (X : Set V) :
    t * X.ncard ≤ d * arcs G X S := by
  unfold arcs
  rw [mul_sum, Set.ncard_eq_toFinset_card', mul_comm t, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun z _ ↦ lo z

lemma arcs_split (G : SimpleGraph V) (X : Set V) (hy : Y ⊆ S) :
    arcs G X S = arcs G X Y + arcs G X (S \ Y) := by
  rw [arcs_symm, arcs_symm G X Y, arcs_symm G X (S \ Y),
    ← arcs_union G Set.disjoint_sdiff_right, Set.union_sdiff_cancel hy]

def Best (G : SimpleGraph V) (d t : ℕ) (U Y : Set V) : Prop :=
  ∀ X ⊆ U, 2 * d * volume G X + t * Y.ncard ≤ 2 * d * volume G Y + t * X.ncard

lemma exists_best (G : SimpleGraph V) (d t : ℕ) (U : Set V) :
    ∃ Y ⊆ U, Best G d t U Y := by
  let score (X : Set V) := ((2 * d * volume G X : ℕ) : ℤ) - (t * X.ncard : ℕ)
  obtain ⟨Y, hY, hmax⟩ := Set.Finite.exists_maximalFor
    score {X | X ⊆ U} (Set.toFinite _) ⟨∅, Set.empty_subset _⟩
  refine ⟨Y, hY, fun X hx ↦ ?_⟩
  have he : score X ≤ score Y := le_of_not_gt fun h ↦ h.not_ge (hmax hx h.le)
  unfold score at he
  omega

lemma Best.degree (h : Best G d t S Y) (hy : Y ⊆ S) (x : V) (hx : x ∈ Y) :
    t ≤ 4 * d * (G.neighborSet x ∩ Y).ncard := by
  have he := h (Y \ {x}) (Set.sdiff_subset.trans hy)
  rw [volume_delete G hx, ← Set.ncard_sdiff_singleton_add_one hx] at he
  linarith

lemma Best.loss (h : Best G d t (S \ W) Y) (hy : Y ⊆ S \ W) (hw : W ⊆ S)
    (ht : 0 < t) (lo : ∀ x, t ≤ d * (G.neighborSet x ∩ S).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ t) :
    (S \ Y).ncard ≤ (2 * d + 1) * W.ncard := by
  let Z := (S \ W) \ Y
  have h₁ : 2 * d * (volume G Z + 2 * arcs G Z Y) ≤ t * Z.ncard := by
    have he := h (S \ W) Set.Subset.rfl
    rw [volume_split G hy, arcs_symm G Y, ← Set.ncard_sdiff_add_ncard_of_subset hy] at he
    unfold Z
    linarith
  have h₂ : t * Z.ncard ≤ d * (arcs G Z W + (arcs G Z Y + volume G Z)) := by
    have he := arcs_lower lo Z
    rw [arcs_split G Z hw, arcs_split G Z hy] at he
    exact he
  have hz : Z.ncard ≤ 2 * d * W.ncard := by
    apply Nat.le_of_mul_le_mul_left _ ht
    have h₃ := Nat.mul_le_mul_left (2 * d) (arcs_le hi Z W)
    linarith [Nat.zero_le (d * arcs G Z Y)]
  have he : S \ Y ⊆ Z ∪ W := by
    intro x hx
    by_cases h : x ∈ W
    · exact .inr h
    · exact .inl ⟨⟨hx.1, h⟩, hx.2⟩
  rw [add_mul, one_mul]
  exact (Set.ncard_le_ncard he).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right hz _))

def unreachable (G : SimpleGraph V) (Y : Set V) : Set V :=
  {x | ¬ ∃ y ∈ Y, G.Adj x y}

lemma unreachable_bound (ht : 0 < t) (lo : ∀ x, t ≤ d * (G.neighborSet x ∩ S).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ t) (hy : Y ⊆ S) :
    (unreachable G Y).ncard ≤ d * (S \ Y).ncard := by
  have ha : arcs G (unreachable G Y) Y = 0 := by
    apply sum_eq_zero
    intro x hx
    have hn : x ∈ unreachable G Y := Set.mem_toFinset.mp hx
    rw [Set.eq_empty_of_forall_notMem
      (show ∀ z, z ∉ G.neighborSet x ∩ Y from fun z hz ↦ hn ⟨z, hz.2, hz.1⟩), Set.ncard_empty]
  apply Nat.le_of_mul_le_mul_left _ ht
  have he := arcs_lower lo (unreachable G Y)
  rw [arcs_split _ _ hy, ha, zero_add] at he
  exact he.trans ((Nat.mul_le_mul_left d (arcs_le hi _ _)).trans_eq (by ring))

/-- The survivor Y can be empty, for example when all of S is forbidden. -/
theorem survivor (ht : 0 < t) (lo : ∀ x, t ≤ d * (G.neighborSet x ∩ S).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ t) (W : Set V) :
    ∃ Y ⊆ S \ W, (∀ x ∈ Y, t ≤ 4 * d * (G.neighborSet x ∩ Y).ncard) ∧
      (unreachable G Y).ncard ≤ d * (2 * d + 1) * W.ncard := by
  obtain ⟨Y, hy, hm⟩ := exists_best G d t (S \ (W ∩ S))
  have hs : Y ⊆ S \ W := fun x hx ↦ ⟨(hy hx).1, fun h ↦ (hy hx).2 ⟨h, (hy hx).1⟩⟩
  refine ⟨Y, hs, hm.degree hy, ?_⟩
  have h := hm.loss hy Set.inter_subset_right ht lo hi
  rw [mul_assoc]
  exact (unreachable_bound ht lo hi (hs.trans Set.sdiff_subset)).trans (Nat.mul_le_mul_left _
    (h.trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard Set.inter_subset_left))))

end Chvatal.Access
