import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.Linarith

/-!
# Cutting rooted trees into connected cells

A rooted piece has all its parent steps except the one at its root.
Removing the descendants of a deepest heavy vertex leaves another
rooted piece. We stop early enough that a nonempty remainder never
has to be reattached. The same cut at a smaller threshold suffices
for the parity correction.
-/

noncomputable section

namespace Chvatal.Cells

open Finset Relation
open scoped Classical

structure Forest (V : Type*) where
  parent : V → V
  depth : V → ℕ
  decreases : ∀ x, parent x ≠ x → depth (parent x) < depth x

namespace Forest

variable {V : Type*} (F : Forest V) {X Y : Finset V} {x y z : V}

def Rooted (X : Finset V) (x : V) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, y ≠ x → F.parent y ∈ X ∧ F.parent y ≠ y

def Step (X : Finset V) (x y : V) : Prop :=
  x ∈ X ∧ F.parent x = y ∧ y ≠ x

def below (X : Finset V) (x : V) : Finset V :=
  X.filter fun y => ReflTransGen (F.Step X) y x

def children [DecidableEq V] (X : Finset V) (x : V) : Finset V :=
  X.filter fun y => F.parent y = x ∧ x ≠ y

theorem mem_below (hx : x ∈ X) : x ∈ F.below X x :=
  mem_filter.mpr ⟨hx, .refl⟩

theorem below_subset : F.below X x ⊆ X := filter_subset _ _

theorem depth_le (h : ReflTransGen (F.Step X) x y) : F.depth y ≤ F.depth x := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨_, rfl, hn⟩ := h
    exact (F.decreases _ hn).le.trans ih

theorem reaches {y : V} (h : F.Rooted X x) (hy : y ∈ X) :
    ReflTransGen (F.Step X) y x := by
  by_cases he : y = x
  · rw [he]
  obtain ⟨hp, hn⟩ := h.2 y hy he
  exact .head ⟨hy, rfl, hn⟩ (reaches h hp)
termination_by F.depth y
decreasing_by exact F.decreases y hn

theorem below_root (h : F.Rooted X x) : F.below X x = X := by
  exact Subset.antisymm F.below_subset fun _ hy => mem_filter.mpr ⟨hy, F.reaches h hy⟩

theorem rooted_below (hx : x ∈ X) : F.Rooted (F.below X x) x := by
  refine ⟨F.mem_below hx, ?_⟩
  intro y hy hn
  obtain ⟨z, ⟨_, rfl, hne⟩, hz⟩ := (mem_filter.mp hy).2.cases_head.resolve_left hn
  refine ⟨mem_filter.mpr ⟨?_, hz⟩, hne⟩
  rcases hz.cases_head with h | ⟨_, h, _⟩
  · exact h.symm ▸ hx
  · exact h.1

variable [DecidableEq V]

theorem rooted_remainder (h : F.Rooted X x) (hy : y ∈ X) (hne : y ≠ x) :
    F.Rooted (X \ F.below X y) x := by
  have hn : x ∉ F.below X y := by
    intro hx
    have hu := F.depth_le (mem_filter.mp hx).2
    have hv := h.2 y hy hne
    exact (F.decreases y hv.2).not_ge (hu.trans (F.depth_le (F.reaches h hv.1)))
  refine ⟨mem_sdiff.mpr ⟨h.1, hn⟩, ?_⟩
  intro z hz hne'
  obtain ⟨hz', hnot⟩ := mem_sdiff.mp hz
  obtain ⟨hp, hne''⟩ := h.2 z hz' hne'
  refine ⟨mem_sdiff.mpr ⟨hp, ?_⟩, hne''⟩
  intro hb
  exact hnot (mem_filter.mpr ⟨hz', .head ⟨hz', rfl, hne''⟩ (mem_filter.mp hb).2⟩)

theorem branches : F.below X x ⊆ insert x ((F.children X x).biUnion (F.below X)) := by
  intro y hy
  obtain ⟨hy', hyx⟩ := mem_filter.mp hy
  rcases hyx.cases_tail with he | ⟨z, hz, hz'⟩
  · exact mem_insert.mpr (Or.inl he.symm)
  · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
      ⟨z, mem_filter.mpr hz', mem_filter.mpr ⟨hy', hz⟩⟩))

variable {D k : ℕ}

theorem cut (hc : ∀ X x, (F.children X x).card ≤ D)
    (h : F.Rooted X x) (hk : k ≤ X.card) (hlarge : D * (k - 1) + 1 < X.card) :
    ∃ Y ⊆ X, (∃ y, F.Rooted Y y) ∧ k ≤ Y.card ∧ Y.card ≤ D * (k - 1) + 1 ∧
      F.Rooted (X \ Y) x := by
  let T := X.filter fun y => k ≤ (F.below X y).card
  have ht : x ∈ T := mem_filter.mpr ⟨h.1, by rwa [F.below_root h]⟩
  obtain ⟨y, hy, hm⟩ := T.exists_max_image F.depth ⟨x, ht⟩
  obtain ⟨hy', hk'⟩ := mem_filter.mp hy
  have hchild (z) (hz : z ∈ F.children X y) : (F.below X z).card ≤ k - 1 := by
    obtain ⟨hz', hzy, hn⟩ := mem_filter.mp hz
    have hh := F.decreases z (hzy.symm ▸ hn)
    rw [hzy] at hh
    have hlt : ¬ k ≤ (F.below X z).card := fun hle =>
      hh.not_ge (hm _ (mem_filter.mpr ⟨hz', hle⟩))
    omega
  have hu : (F.below X y).card ≤ D * (k - 1) + 1 := by
    refine (card_le_card F.branches).trans ((card_insert_le _ _).trans ?_)
    refine Nat.add_le_add_right (card_biUnion_le.trans ?_) 1
    exact (sum_le_card_nsmul _ _ _ hchild).trans (Nat.mul_le_mul_right _ (hc _ _))
  refine ⟨_, F.below_subset, ⟨_, F.rooted_below hy'⟩, hk', hu, F.rooted_remainder h hy' ?_⟩
  rintro rfl
  rw [F.below_root h] at hu
  exact hlarge.not_ge hu

def Good (k m : ℕ) (X : Finset V) : Prop :=
  k ≤ X.card ∧ X.card ≤ m ∧ ∃ x, F.Rooted X x

theorem partition {m : ℕ} (hc : ∀ X x, (F.children X x).card ≤ D)
    (hu : D * (k - 1) + 1 + k ≤ m) (hk : k ≤ X.card) (h : F.Rooted X x) :
    ∃ P : Finpartition X, ∀ Y ∈ P.parts, F.Good k m Y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hsmall : X.card ≤ m
    · have hne : X ≠ ⊥ := nonempty_iff_ne_empty.mp ⟨x, h.1⟩
      refine ⟨Finpartition.indiscrete hne, ?_⟩
      intro Y hY
      have hy : Y = X := mem_singleton.mp hY
      exact hy.symm ▸ (show F.Good k m X from ⟨hk, hsmall, x, h⟩)
    obtain ⟨Y, hy, hr, hl, hh, hrest⟩ := F.cut hc h hk (by omega)
    have hne : Y ≠ ⊥ := nonempty_iff_ne_empty.mp ⟨_, hr.choose_spec.1⟩
    have hlt : X \ Y ⊂ X := by
      refine (ssubset_iff_of_subset sdiff_subset).mpr ?_
      exact ⟨_, hy hr.choose_spec.1, fun h => (mem_sdiff.mp h).2 hr.choose_spec.1⟩
    obtain ⟨P, hp⟩ := ih _ hlt (by rw [card_sdiff_of_subset hy]; omega) hrest
    refine ⟨P.extend hne disjoint_sdiff.symm (sdiff_union_of_subset hy), ?_⟩
    intro W hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨hl, by omega, hr⟩
    · exact hp W hw

private theorem split_part {m : ℕ} (hc : ∀ X x, (F.children X x).card ≤ D)
    (hk : 0 < k) (hu : D * (k - 1) + 1 + k ≤ X.card)
    (hm : X.card ≤ m) (h : F.Rooted X x) :
    ∃ P : Finpartition X, (∀ Y ∈ P.parts, F.Good k m Y) ∧ P.parts.card = 2 := by
  obtain ⟨Y, hy, hr, hl, hh, hrest⟩ :=
    F.cut hc (k := k) h (by omega) (by omega)
  have hne : Y ≠ ⊥ := nonempty_iff_ne_empty.mp ⟨_, hr.choose_spec.1⟩
  have hn : X \ Y ≠ ⊥ := nonempty_iff_ne_empty.mp ⟨_, hrest.1⟩
  let P := Finpartition.indiscrete hn
  refine ⟨P.extend hne disjoint_sdiff.symm (sdiff_union_of_subset hy), ?_, ?_⟩
  · intro W hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨hl, by omega, hr⟩
    · have he : W = X \ Y := mem_singleton.mp hw
      subst W
      refine ⟨?_, ?_, x, hrest⟩ <;> rw [card_sdiff_of_subset hy] <;> omega
  · rw [Finpartition.card_extend]
    exact congrArg (· + 1) (card_singleton _)

/-- Refine all the rooted pieces and, if necessary, split one additional
piece to obtain even parity. -/
theorem even_partition {m s : ℕ} (hc : ∀ X x, (F.children X x).card ≤ D)
    (hk : 0 < k) (hks : D * (k - 1) + 1 + k ≤ s) (hs : D * (s - 1) + 1 + s ≤ m)
    (P : Finpartition X) (hp : ∀ Y ∈ P.parts, s ≤ Y.card ∧ ∃ x, F.Rooted Y x) :
    ∃ Q : Finpartition X, Even Q.parts.card ∧ ∀ Y ∈ Q.parts, F.Good k m Y := by
  have hr (Y) (hy : Y ∈ P.parts) : ∃ Q : Finpartition Y, ∀ W ∈ Q.parts, F.Good s m W := by
    obtain ⟨hl, x, hx⟩ := hp Y hy
    exact F.partition hc hs hl hx
  choose Q hQ using hr
  let T := P.bind Q
  have ht (Y) (hy : Y ∈ T.parts) : F.Good s m Y := by
    obtain ⟨W, hw, hY⟩ := Finpartition.mem_bind.mp hy
    exact hQ W hw Y hY
  have ht' (Y) (hy : Y ∈ T.parts) : F.Good k m Y :=
    ⟨le_trans (by omega : k ≤ s) (ht Y hy).1, (ht Y hy).2⟩
  by_cases he : Even T.parts.card
  · exact ⟨T, he, ht'⟩
  have hne : T.parts.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at he
  obtain ⟨Z, hz⟩ := hne
  have hsplit (Y) (hy : Y ∈ T.parts) :
      ∃ U : Finpartition Y, (∀ W ∈ U.parts, F.Good k m W) ∧
        U.parts.card = 1 + if Y = Z then 1 else 0 := by
    by_cases h : Y = Z
    · obtain ⟨hl, hu, y, hr⟩ := ht Y hy
      rw [ite_eq_left h]
      exact F.split_part hc hk (hks.trans hl) hu hr
    · refine ⟨Finpartition.indiscrete (T.ne_bot hy), ?_, ?_⟩
      · intro W hw
        rw [show W = Y from mem_singleton.mp hw]
        exact ht' _ hy
      · simp [Finpartition.indiscrete, h]
  choose U hu hcard using hsplit
  refine ⟨T.bind U, ?_, ?_⟩
  · rw [Finpartition.card_bind]
    have heq : ∑ Y ∈ T.parts.attach, (U Y.val Y.property).parts.card =
        ∑ Y ∈ T.parts, (1 + if Y = Z then 1 else 0 : ℕ) := by
      rw [← T.parts.sum_attach (fun Y => (1 + if Y = Z then 1 else 0 : ℕ))]
      exact sum_congr rfl fun Y _ => hcard _ _
    rw [heq, sum_add_distrib, sum_ite_eq']
    simpa [hz, Nat.even_add_one] using he
  · intro Y hy
    obtain ⟨W, hw, hY⟩ := Finpartition.mem_bind.mp hy
    exact hu W hw Y hY

end Forest

end Chvatal.Cells
