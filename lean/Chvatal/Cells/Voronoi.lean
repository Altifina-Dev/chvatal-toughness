import Chvatal.Cells.Centers
import Chvatal.Cells.Partition

/-!
# Shortest-path forests and the classes of centers

For each mark we choose a step that decreases the distance to the set
of centers. Following these steps resolves ties consistently, since
all marks on the same downward chain reach the same center.
-/

noncomputable section

namespace Chvatal.Cells.Links

open Finset SimpleGraph Relation
open scoped Classical

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links G R Z d} {B : I → Finset V}

namespace Centers

variable (C : L.Centers s B)

private theorem located (x : R) : ∃ n : ℕ, ∃ y ∈ C.chosen, x ∈ L.ball y n := by
  obtain ⟨y, hy, hy'⟩ := C.covers x
  exact ⟨_, y, hy', L.symm hy⟩

def level (x : R) : ℕ := Nat.find (C.located x)

theorem level_le {x y : R} {n : ℕ} (hy : y ∈ C.chosen) (hx : x ∈ L.ball y n) :
    C.level x ≤ n := Nat.find_min' (C.located x) ⟨y, hy, hx⟩

theorem level_le_cover (x : R) : C.level x ≤ coverRadius d s := by
  obtain ⟨y, hy, hy'⟩ := C.covers x
  exact C.level_le hy' (L.symm hy)

theorem reaches (x : R) : ∃ y ∈ C.chosen, x ∈ L.ball y (C.level x) :=
  Nat.find_spec (C.located x)

theorem level_zero {x : R} : C.level x = 0 ↔ x ∈ C.chosen := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := C.reaches x
    rw [hx, ball, mem_singleton] at hxy
    exact hxy.symm ▸ hy
  · intro hx
    exact Nat.eq_zero_of_le_zero (C.level_le hx (L.ball_self _ 0))

theorem step (x : R) : ∃ y ∈ L.star x,
    (C.level x = 0 ∧ y = x) ∨ C.level x = C.level y + 1 := by
  obtain ⟨z, hz, hx⟩ := C.reaches x
  cases h : C.level x with
  | zero => exact ⟨x, L.mem_star.mpr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
  | succ n =>
    rw [h] at hx
    obtain ⟨y, hy, hxy⟩ := L.mem_ball.mp hx
    refine ⟨y, L.star_symm hxy, Or.inr ?_⟩
    have hu := C.level_le hz hy
    obtain ⟨w, hw, hy'⟩ := C.reaches y
    have hl := C.level_le hw (L.mem_ball.mpr ⟨y, hy', hxy⟩)
    omega

def forest : Forest R where
  parent x := (C.step x).choose
  depth := C.level
  decreases x h := by
    have hh := ((C.step x).choose_spec.2.resolve_left (fun hn => h hn.2))
    exact Nat.lt_of_succ_le hh.ge

theorem parent_mem (x : R) : C.forest.parent x ∈ L.star x := (C.step x).choose_spec.1

theorem fixed_iff {x : R} : C.forest.parent x = x ↔ x ∈ C.chosen := by
  rw [← C.level_zero]
  have h : (C.level x = 0 ∧ C.forest.parent x = x) ∨
      C.level x = C.level (C.forest.parent x) + 1 := (C.step x).choose_spec.2
  constructor
  · intro hx
    rw [hx] at h
    exact (h.resolve_right (by omega)).1
  · intro hx
    exact (h.resolve_right (by omega)).2

def root (x : R) : R :=
  if _h : C.forest.parent x = x then x else root (C.forest.parent x)
termination_by C.forest.depth x
decreasing_by exact C.forest.decreases _ _h

theorem root_fixed {x : R} (h : x ∈ C.chosen) : C.root x = x := by
  rw [root, dite_eq_left (C.fixed_iff.mpr h)]

theorem root_parent (x : R) : C.root (C.forest.parent x) = C.root x := by
  by_cases h : C.forest.parent x = x
  · rw [h]
  · conv => rhs; rw [root, dite_eq_right h]

theorem root_info (x : R) : C.root x ∈ C.chosen ∧ x ∈ L.ball (C.root x) (C.level x) := by
  by_cases h : C.forest.parent x = x
  · have hc := C.fixed_iff.mp h
    rw [C.root_fixed hc]
    exact ⟨hc, L.ball_self _ _⟩
  have hh := root_info (C.forest.parent x)
  rw [C.root_parent] at hh
  have hd : C.level (C.forest.parent x) + 1 ≤ C.level x := C.forest.decreases _ h
  exact ⟨hh.1, L.ball_mono _ hd (L.mem_ball.mpr
    ⟨_, hh.2, L.star_symm (C.parent_mem _)⟩)⟩
termination_by C.forest.depth x
decreasing_by exact C.forest.decreases _ h

theorem inner_same {x y : R} (hx : x ∈ C.chosen) (hy : y ∈ L.ball x (nearRadius d s / 2)) :
    C.root y = x := by
  have h := C.level_le hx hy
  have hh := L.triangle (C.root_info y).2 (L.symm hy)
  exact C.separated _ (C.root_info y).1 x hx (L.ball_mono _ (by omega) hh)

def classes : Finpartition (univ : Finset R) := Finpartition.ofSetoid (Setoid.ker C.root)

theorem mem_class {x y : R} : y ∈ C.classes.part x ↔ C.root x = C.root y := by
  change y ∈ (Finpartition.ofSetSetoid (Setoid.ker C.root) univ).part x ↔ _
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
  exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, mem_univ _, h⟩⟩

theorem large_classes (X : Finset R) (hx : X ∈ C.classes.parts) :
    s ≤ X.card ∧ ∃ x, C.forest.Rooted X x := by
  obtain ⟨x, h⟩ := C.classes.nonempty_of_mem_parts hx
  rw [← C.classes.part_eq_of_mem hx h]
  refine ⟨(C.inner (C.root x)).trans (card_le_card ?_), C.root x,
    C.mem_class.mpr (C.root_fixed (C.root_info x).1).symm, ?_⟩
  · intro y hy
    exact C.mem_class.mpr (C.inner_same (C.root_info x).1 hy).symm
  · intro y hy hn
    have hh := C.mem_class.mp hy
    refine ⟨C.mem_class.mpr (hh.trans (C.root_parent y).symm), ?_⟩
    intro he
    exact hn ((C.root_fixed (C.fixed_iff.mp he)).symm.trans hh.symm)

private theorem child_spec {W : Type*} [DecidableEq W] (F : Forest W) {X : Finset W} {x y : W}
    (hy : y ∈ F.children X x) : y ∈ X ∧ F.parent y = x ∧ x ≠ y := mem_filter.mp hy

theorem child_count (hdeg : ∀ v, (L.incident v).card ≤ D₀ d) (X : Finset R) (x : R) :
    (C.forest.children X x).card ≤ D₀ d := by
  let T := (L.incident x).image fun j => if j.1 = x then L.head j else j.1
  have hsub : C.forest.children X x ⊆ T := by
    intro y hy
    obtain ⟨_, he, hn⟩ := child_spec C.forest hy
    have hh := L.star_symm (C.parent_mem y)
    rw [he] at hh
    exact (mem_insert.mp hh).resolve_left hn.symm
  exact (card_le_card hsub).trans (card_image_le.trans (hdeg _))

theorem below_distance {X : Finset R} {x y : R}
    (h : ReflTransGen (C.forest.Step X) x y) : x ∈ L.ball y (C.level x - C.level y) := by
  induction h with
  | refl => exact L.ball_self _ _
  | @tail z y h hstep ih =>
    obtain ⟨_, he, hn⟩ := hstep
    have hp : C.level y < C.level z := by
      rw [← he]
      exact C.forest.decreases _ (he.symm ▸ hn)
    have hu : C.level z ≤ C.level x := C.forest.depth_le h
    have hzy : z ∈ L.star y := by rw [← he]; exact L.star_symm (C.parent_mem _)
    have h₁ : z ∈ L.ball y 1 := L.mem_ball.mpr ⟨y, L.ball_self _ _, hzy⟩
    exact L.ball_mono _ (by omega) (L.triangle h₁ ih)

theorem below_bound (X : Finset R) (x : R)
    (hx : x ∉ L.shallow (shallowRadius d s) C.chosen) :
    ((C.forest.below X x).card : ℝ) ≤ (s : ℝ) ^ (0.055 : ℝ) := by
  have h : shallowRadius d s < C.level x := by
    by_contra! hle
    exact hx (mem_biUnion.mpr ⟨_, (C.root_info x).1, L.ball_mono _ hle (C.root_info x).2⟩)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (C.outer x)
  intro y hy
  exact L.ball_mono _ (by have := C.level_le_cover y; omega)
    (C.below_distance (mem_filter.mp hy).2)

end Centers

end Chvatal.Cells.Links
