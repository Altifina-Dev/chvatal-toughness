import Chvatal.Access.OneLevel
import Chvatal.Cells.Bridge
import Chvatal.Cells.Charges
import Chvatal.Cells.Collector
import Chvatal.Cells.Estimates
import Chvatal.Cells.Layer
import Chvatal.Cells.Offers
import Chvatal.Cells.Partition
import Chvatal.Cells.Projection
import Chvatal.Cells.Tree
import Chvatal.Cells.Uniform
import Chvatal.Choices
import Chvatal.Cuts.Fibres
import V49Supply

/- Chvatal.V49.Collector.CellsForest -/
section

/-!
# Shortest-path forests and the classes of centers

For each mark we choose a step that decreases the distance to the set
of centers. Following these steps resolves ties consistently, since
all marks on the same downward chain reach the same center.
-/

noncomputable section

namespace Chvatal.V49.Collector

open Finset SimpleGraph Relation Marks
open Chvatal.Cells (Forest)
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {R Z : Set V} {s : ℕ}

abbrev Centers (L : Paths G R Z) (s : ℕ) (B : I → Finset V) := L.Centers s B

variable {L : Paths G R Z} {B : I → Finset V}

namespace Centers

variable (C : Centers L s B)

private theorem located (x : R) : ∃ n : ℕ, ∃ y ∈ C.chosen, x ∈ L.ball y n := by
  obtain ⟨y, hy, hy'⟩ := C.covers x
  exact ⟨_, y, hy', L.symm hy⟩

def level (x : R) : ℕ := Nat.find (C.located x)

theorem level_le {x y : R} {n : ℕ} (hy : y ∈ C.chosen) (hx : x ∈ L.ball y n) :
    C.level x ≤ n := Nat.find_min' (C.located x) ⟨y, hy, hx⟩

theorem level_le_cover (x : R) : C.level x ≤ coverRadius s := by
  obtain ⟨y, hy, hy'⟩ := C.covers x
  exact C.level_le hy' (L.symm hy)

theorem reaches (x : R) : ∃ y ∈ C.chosen, x ∈ L.ball y (C.level x) :=
  Nat.find_spec (C.located x)

theorem level_zero {x : R} : C.level x = 0 ↔ x ∈ C.chosen := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := C.reaches x
    rw [hx, Paths.ball, mem_singleton] at hxy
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

theorem inner_same {x y : R} (hx : x ∈ C.chosen) (hy : y ∈ L.ball x (nearRadius s / 2)) :
    C.root y = x := by
  have h := C.level_le hx hy
  have hh := L.triangle (C.root_info y).2 (L.symm hy)
  exact C.separated _ (C.root_info y).1 x hx (L.ball_mono _ (by omega) hh)

section

variable [Fintype V]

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

end

private theorem child_spec {W : Type*} [DecidableEq W] (F : Forest W) {X : Finset W} {x y : W}
    (hy : y ∈ F.children X x) : y ∈ X ∧ F.parent y = x ∧ x ≠ y := mem_filter.mp hy

theorem child_count (hdeg : ∀ v, (L.incident v).card ≤ Δ) (X : Finset R) (x : R) :
    (C.forest.children X x).card ≤ Δ := by
  let T := (L.incident x).image fun j => if L.left j = x then L.right j else L.left j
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
    (hx : x ∉ L.shallow (shallowRadius s) C.chosen) :
    ((C.forest.below X x).card : ℝ) ≤ (s : ℝ) ^ (0.3211 : ℝ) := by
  have h : shallowRadius s < C.level x := by
    by_contra! hle
    exact hx (mem_biUnion.mpr ⟨_, (C.root_info x).1, L.ball_mono _ hle (C.root_info x).2⟩)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (C.outer x)
  intro y hy
  exact L.ball_mono _ (by have := C.level_le_cover y; omega)
    (C.below_distance (mem_filter.mp hy).2)

end Centers

end Chvatal.V49.Collector

end

end

/- Chvatal.V49.Collector.Cells -/
section

/-!
# Even partitions into rooted cells

Each cell carries its actual tree on marks, with the original connector
remembered for each edge. The rooted pieces use the same parent steps
as the original center forest, and hence preserve descendant bounds.
-/

noncomputable section

namespace Chvatal.V49.Collector

open Finset SimpleGraph Marks
open scoped Classical

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {s : ℕ}

private theorem split_sizes {D : ℕ} (hD : 1 ≤ D) (hs : 6 ≤ s) :
    ∃ k : ℕ, 0 < k ∧ s ≤ 3 * D * k ∧ D * (k - 1) + 1 + k ≤ s ∧
      D * (s - 1) + 1 + s ≤ 10 * D * s := by
  let q := s / (3 * D)
  have hu : 3 * D * q ≤ s := Nat.mul_div_le _ _
  have hl : s ≤ 3 * D * (q + 1) := by
    have hh := Nat.mod_lt s (show 0 < 3 * D by omega)
    have ht := Nat.mod_add_div s (3 * D)
    unfold q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq : q ≤ D * q := Nat.le_mul_of_pos_left _ hD
  have h₁ : s ≤ D * s := Nat.le_mul_of_pos_left _ hD
  have h₂ : D * (s - 1) ≤ D * s := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [Nat.mul_assoc] at hu
  refine ⟨q + 1, Nat.succ_pos _, hl, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · rw [Nat.mul_assoc 10]
    omega

variable (L : Paths G R Z) {B : I → Finset V}

/-- The sizes are recorded without rounding. The first inequality is
equivalent to s/(3Δ) ≤ |X| and the second upper bound equals
30Δ² times this lower bound. -/
structure Division (s : ℕ) (B : I → Finset V) where
  bounds : L.Bounds s
  disjoint : Disjoint R Z
  large : 100000 ≤ scale s
  centers : Centers L s B
  cells : Finpartition (univ : Finset R)
  even : Even cells.parts.card
  size : ∀ X ∈ cells.parts, s ≤ 3 * Δ * X.card ∧ X.card ≤ 10 * Δ * s
  rooted : ∀ X ∈ cells.parts, ∃ r, centers.forest.Rooted X r

theorem Centers.divide {L : Paths G R Z} (C : Centers L s B)
    (hL : L.Bounds s) (hdis : Disjoint R Z) (hs : 6 ≤ s) (ht : 100000 ≤ scale s) :
    Nonempty (Division L s B) := by
  obtain ⟨k, hk, hl, hks, hm⟩ := split_sizes (D := Δ) (by decide) hs
  obtain ⟨P, he, hp⟩ := C.forest.even_partition (C.child_count (fun v => (hL.degree v).2)) hk hks hm
    C.classes C.large_classes
  exact ⟨hL, hdis, ht, C, P, he, (fun X hX => ⟨hl.trans (Nat.mul_le_mul_left _ (hp X hX).1),
    (hp X hX).2.1⟩), fun X hX => (hp X hX).2.2⟩

namespace Division

variable {L} (A : Division L s B)

def tree (X : Finset R) := A.centers.forest.graph X

theorem isTree {X : Finset R} (h : X ∈ A.cells.parts) : (A.tree X).IsTree := by
  obtain ⟨r, hr⟩ := A.rooted _ h
  exact A.centers.forest.isTree hr

def root {X : Finset R} (h : X ∈ A.cells.parts) : X :=
  ⟨(A.rooted _ h).choose, (A.rooted _ h).choose_spec.1⟩

theorem distance {X : Finset R} (h : X ∈ A.cells.parts) (x : X) :
    (((A.tree X).dist x (A.root h)) : ℝ) ≤ 2.3 * scale s :=
  (Nat.cast_le.mpr ((A.centers.forest.distance (A.rooted _ h).choose_spec x).trans
    (A.centers.level_le_cover _))).trans A.centers.depth

def shallow : Finset R := L.shallow (shallowRadius s) A.centers.chosen

theorem weight (i : I) :
    ∑ y ∈ A.shallow, L.markWeight (B i) y ≤ (s : ℝ) ^ (1.9751 : ℝ) :=
  A.centers.shallow_bound i

def descendants (X : Finset R) (x : R) : Finset R := A.centers.forest.below X x

theorem descendant_bound (X : Finset R) (x : R) (hx : x ∉ A.shallow) :
    ((A.descendants X x).card : ℝ) ≤ (s : ℝ) ^ (0.3211 : ℝ) :=
  A.centers.below_bound X x hx

theorem realizes {X : Finset R} {x y : X} (h : (A.tree X).Adj x y) :
    ∃ j : L.used, s(L.left j, L.right j) = s(x.val, y.val) := by
  have hh : y.val ∈ L.star x.val := by
    rcases h.2 with he | he
    · exact he ▸ A.centers.parent_mem x.val
    · exact L.star_symm (he ▸ A.centers.parent_mem y.val)
  rcases L.mem_star.mp hh with he | ⟨j, hj⟩
  · exact (h.1 (Subtype.ext he.symm)).elim
  · exact ⟨j, Sym2.eq_iff.mpr (hj.imp_right And.symm)⟩

end Division

/-- An even partition satisfying the numerical cell bounds in Section 8.3. -/
theorem cells [Fintype I] (hL : L.Bounds s) (hdis : Disjoint R Z)
    (hs : 6 ≤ s) (ht : 100000 ≤ scale s) (B : I → Finset V)
    (hb : ∀ i, ((B i).card : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ))
    (hb' : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) :
    Nonempty (Division L s B) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  obtain ⟨C⟩ := L.centers hL hdis hs' ht B hb hb'
  exact Centers.divide C hL hdis hs ht

end Chvatal.V49.Collector

end

end

/- Chvatal.V49.Collector.CellsCharges -/
section

/-!
# Label sizes and the costs of keeping a path

The label of each mark records its cell. Charge a path only for
its nonshallow marks and the connectors owned by those marks.
The charges at one vertex all arise from descendants of one owner.
-/

noncomputable section

namespace Chvatal.V49.Collector

open Finset SimpleGraph Marks
open Chvatal.Cells (sum_inter)
open scoped Classical

def σ (s : ℕ) : ℝ := s / (3 * (Δ : ℝ))

def ratio : ℕ := 30 * Δ^2

def μ₀ (s : ℕ) : ℝ := 7 * ((Δ : ℝ)+1) * scale s

namespace Division

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {s : ℕ}
    {L : Paths G R Z} {B : I → Finset V} (A : Division L s B)

abbrev Label := ↥A.cells.parts

def label (x : R) : A.Label := ⟨A.cells.part x, A.cells.part_mem.mpr (mem_univ _)⟩

theorem fiber (k : A.Label) : {v | A.label v = k}.ncard = k.val.card := by
  have he : {v | A.label v = k} = (↑k.val : Set R) := by
    ext x
    constructor
    · intro hx
      have hh : A.cells.part x = k.val := congrArg Subtype.val (show A.label x = k from hx)
      exact hh ▸ A.cells.mem_part (mem_univ x)
    · intro hx
      exact Subtype.ext (A.cells.part_eq_of_mem k.property hx)
  rw [he, Set.ncard_coe_finset]

theorem fiber_bounds (k : A.Label) :
    σ s ≤ ({v | A.label v = k}.ncard : ℝ) ∧
      ({v | A.label v = k}.ncard : ℝ) ≤ ratio * σ s := by
  have hD : 0 < (Δ : ℝ) := Nat.cast_pos.mpr (by decide)
  obtain ⟨hl, hu⟩ := A.size _ k.property
  rw [A.fiber, σ, div_le_iff₀' (by positivity)]
  refine ⟨by exact_mod_cast hl, (Nat.cast_le.mpr hu).trans_eq ?_⟩
  unfold ratio
  push_cast
  field_simp
  ring

theorem sizes (hs : 1 ≤ s) :
    Cuts.Sizes A.label ⌈σ s⌉₊ (ratio) := by
  have hD : 0 < Δ := by decide
  have hmin : 0 < σ s := by
    have hh : 0 < s := hs
    unfold σ
    positivity
  refine ⟨Nat.ceil_pos.mpr hmin, by unfold ratio; positivity, fun k => ?_, fun k => ?_⟩
  · exact Nat.ceil_le.mpr (A.fiber_bounds k).1
  · have hh := (A.fiber_bounds k).2.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
    exact_mod_cast hh

theorem label_iff {x : R} {i : A.Label} : A.label x = i ↔ x ∈ i.val := by
  constructor
  · intro h
    rw [← h]
    exact A.cells.mem_part (mem_univ _)
  · intro h
    exact Subtype.ext (A.cells.part_eq_of_mem i.property h)

theorem even_labels : Even (Nat.card A.Label) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact A.even

theorem nontrivial_labels [Nonempty R] : Nontrivial A.Label := by
  have hh : 0 < Fintype.card A.Label :=
    Fintype.card_pos_iff.mpr ⟨A.label (Classical.arbitrary R)⟩
  have he := A.even_labels
  rw [Nat.card_eq_fintype_card] at he
  obtain ⟨n, hn⟩ := he
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

def path (x : R) : Finset R := A.centers.forest.ancestors (A.cells.part x) x

def charge (x : R) : Finset V := (A.path x \ A.shallow).biUnion L.block

def cost (i : I) (x : R) : ℝ := ((A.charge x ∩ B i).card : ℝ)

theorem charge_card (x : R) :
    (A.charge x).card ≤ (coverRadius s + 1) * (Δ + 1) := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun y _ => L.block_card A.bounds y)).trans ?_)
  exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans
    ((A.centers.forest.ancestor_bound _ _).trans
      (Nat.add_le_add_right (A.centers.level_le_cover _) 1)))

theorem charge_log (x : R) :
    ((A.charge x).card : ℝ) ≤ μ₀ s := by
  refine (Nat.cast_le.mpr (A.charge_card x)).trans ?_
  push_cast
  unfold μ₀
  have hh : (coverRadius s : ℝ)+1 ≤ 7 * scale s := by linarith only [A.centers.depth,A.large]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (Δ:ℝ)+1)).trans_eq (by ring)

theorem mem_charge {x : R} {v : V} (hv : v ∈ A.charge x) :
    ∃ y ∉ A.shallow, v ∈ L.block y ∧ x ∈ A.descendants (A.cells.part y) y := by
  obtain ⟨y, hy, hv⟩ := mem_biUnion.mp hv
  obtain ⟨hy', hy''⟩ := mem_sdiff.mp hy
  obtain ⟨hpart, hpath⟩ := mem_filter.mp hy'
  refine ⟨y, hy'', hv, ?_⟩
  rw [A.cells.part_eq_of_mem (A.cells.part_mem.mpr (mem_univ x)) hpart]
  exact mem_filter.mpr ⟨A.cells.mem_part (mem_univ _), hpath⟩

theorem charge_bound (v : V) :
    ((univ.filter fun x => v ∈ A.charge x).card : ℝ) ≤ (s : ℝ) ^ (0.3211 : ℝ) := by
  by_cases hv : ∃ x, v ∈ A.charge x
  · obtain ⟨x, hx⟩ := hv
    obtain ⟨y, hy, hblock, _⟩ := A.mem_charge hx
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (A.descendant_bound (A.cells.part y) y hy)
    intro z hz
    obtain ⟨u, _, hu, hzu⟩ := A.mem_charge (mem_filter.mp hz).2
    rw [L.block_unique A.disjoint hblock hu]
    exact hzu
  · have he : (univ.filter fun x => v ∈ A.charge x) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hv ⟨x, (mem_filter.mp hx).2⟩
    rw [he, card_empty, Nat.cast_zero]
    positivity

theorem cost_bound {i : I}
    (hb : ((B i).card : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) :
    ∑ x, A.cost i x ≤ (s : ℝ) ^ (2.4648 : ℝ) := by
  have hh := sum_inter _ (B i) (A.charge_bound)
  simp_rw [inter_comm (B i)] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add' (by positivity) (by norm_num),
    show (2.1437 : ℝ) + 0.3211 = 2.4648 by norm_num]

end Division

end Chvatal.V49.Collector

end

end

/- Chvatal.V49.Collector.CellsScale -/
section

/-!
# Cell scales at the numerical threshold

Two powers of the minimum degree on the marks are below t.
This gives a lower bound on the logarithmic scale. A small power
of s absorbs both that scale and the maximum block size.
-/

namespace Chvatal.V49.Collector

open Quant Marks

variable {s : ℕ}

theorem scale_large (hs : t^60000 ≤ s) : 100000 ≤ scale s := by
  have hd : (1:ℝ) < δ₀ := by norm_num [δ₀]
  have hlog := Real.log_pos hd
  have ht : 0 < (t:ℝ) := by norm_num [t]
  have hh : (t:ℝ)^60000 ≤ s := by exact_mod_cast hs
  have hs' := Real.log_le_log (pow_pos ht 60000) hh
  have h₂ : (δ₀:ℝ)^2 ≤ t := by norm_num [δ₀,t]
  have hu := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at hu hs'
  rw [scale,le_div_iff₀ hlog]
  push_cast at hu hs'
  linarith only [hu,hs',hlog]

theorem mu_small (hs : t^60000 ≤ s) : μ₀ s ≤ (s:ℝ)^(0.001:ℝ) := by
  have hp : 0 < s := (pow_pos (by decide : 0 < t) 60000).trans_le hs
  have hp' : 0 < (s:ℝ) := by exact_mod_cast hp
  have hl := scale_large hs
  have hd : (0.5:ℝ) ≤ Real.log δ₀ := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num [δ₀] : (0:ℝ) < (δ₀:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num [δ₀] at hh ⊢
    linarith
  have hw : scale s ≤ 4000 * (s:ℝ)^(0.0005:ℝ) := by
    have he : scale s * Real.log δ₀ = Real.log s :=
      div_mul_cancel₀ _ (by linarith : Real.log δ₀ ≠ 0)
    rw [Real.rpow_def_of_pos hp']
    have hm := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ scale s)
    linarith only [he,hm,Real.add_one_le_exp (Real.log s * 0.0005)]
  have hc : 7*((Δ:ℝ)+1)*4000 ≤ (s:ℝ)^(0.0005:ℝ) := by
    rw [← scale_mul hp]
    have hj : ↑(2:ℕ) ≤ scale s * (0.0005:ℝ) := by push_cast; linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num [δ₀]) hj)
    rw [Real.rpow_natCast]
    norm_num [δ₀,Δ]
  unfold μ₀
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 7*((Δ:ℝ)+1))).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp',show (0.0005:ℝ)+0.0005 = 0.001 by norm_num]

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.MatchScale -/
section

/-!
# Counting conflicts between the saved offers

The length of a strand is bounded directly in terms of m. Only
the remaining factors need to be expressed in powers of s, so the
estimate works for any s with s^400 at most m.
-/

namespace Chvatal.V49.Collector

open Quant Marks Chvatal.Cells

variable {m s : ℕ}

private lemma pullback_small (hs : t^60000 ≤ s) :
    (t:ℝ)^(1.085:ℝ) ≤ (s:ℝ)^(0.001:ℝ) := by
  rw [← ell_power (by decide : 1 < t) (Roots.one_le hs),← Real.rpow_mul (Nat.cast_nonneg t)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num [t]) (by linarith only [Roots.log_large hs])

private lemma coefficient_small (hs : t^60000 ≤ s) :
    10*(4*(Roots.rounds s:ℝ)+2) + 20*Δ*(⌈1/βR⌉₊:ℝ) ≤ (s:ℝ)^(0.002:ℝ) := by
  have he : ell t s ≤ Marks.scale s := by
    have hh : (1:ℝ) ≤ s := by exact_mod_cast Roots.one_le hs
    exact div_le_div_of_nonneg_left (Real.log_nonneg hh)
      (Real.log_pos (by norm_num [δ₀])) (Real.log_le_log (by norm_num [δ₀]) (by norm_num [δ₀,t]))
  have hj : (Roots.rounds s : ℝ) < 1.72 * ell t s + 1 :=
    Nat.ceil_lt_add_one (by linarith only [Roots.log_large hs])
  have hk : (⌈1/βR⌉₊:ℝ) ≤ 10^10 := by
    exact_mod_cast (show ⌈1/βR⌉₊ ≤ 10^10 from Nat.ceil_le.mpr (by norm_num [βR,k]))
  have hμ : 10^10 ≤ (s:ℝ)^(0.001:ℝ) :=
    le_trans (by norm_num [t]) ((Real.rpow_le_rpow_of_exponent_le (by norm_num [t] : 1 ≤ (t:ℝ))
      (show (1:ℝ) ≤ 1.085 by norm_num)).trans (pullback_small hs))
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (Roots.one_le hs)
  rw [show (0.002:ℝ) = 0.001+0.001 by norm_num,Real.rpow_add hs']
  have hm := mu_small hs
  unfold μ₀ at hm
  refine le_trans ?_ (mul_le_mul hμ hm (by have := scale_large hs; positivity) (by positivity))
  unfold Δ
  push_cast
  linarith only [he,hj,hk,scale_large hs]

private lemma width_upper (hs : t^60000 ≤ s) (hm : s^400 ≤ m) :
    (s:ℝ) ≤ (m:ℝ)^(0.0026:ℝ) ∧ (Roots.width m:ℝ)+1 ≤ 5*(m:ℝ)^(0.0026:ℝ) := by
  have he : (s:ℝ)^400 ≤ m := by exact_mod_cast hm
  have h₁ := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 0.0026)
  have hp : (1:ℝ) ≤ s := by exact_mod_cast Roots.one_le hs
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg s)] at h₁
  have hh : (s:ℝ) ≤ (m:ℝ)^(0.0026:ℝ) := by
    refine le_trans ?_ h₁
    exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
  refine ⟨hh,?_⟩
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)^(0.0026:ℝ))
  unfold Roots.width
  push_cast
  linarith only [hu,hp,hh]

private lemma combine {a b k v p m s w : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hs' : s ≤ m) (hb : b ≤ 5*m) (hc : 10*a + 20*k ≤ w) :
    (2*a*(b*v)+2*(10*k*s*v))*p ≤ m*(w*v*p) := by
  have h₁ := mul_le_mul_of_nonneg_left hb ha
  have h₂ := mul_le_mul_of_nonneg_left hs' hk
  have h₃ := mul_le_mul_of_nonneg_left hc hm
  have h : 2*a*b + 20*k*s ≤ m*w := by linarith only [h₁,h₂,h₃]
  calc
    _ = (2*a*b+20*k*s)*v*p := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hv) hp).trans_eq (by ring)

theorem conflict_limit (hs : t^60000 ≤ s) (hm : s^400 ≤ m) :
    (2*(4*(Roots.rounds s:ℝ)+2)*(((Roots.width m:ℝ)+1)*(s:ℝ)^(3.74:ℝ)) +
      2*(10*Δ*(s:ℝ)*((⌈1/βR⌉₊:ℝ)*(s:ℝ)^(3.74:ℝ))))*(t:ℝ)^(1.085:ℝ) ≤
      (m:ℝ)^(0.012:ℝ) := by
  obtain ⟨h₁,h₂⟩ := width_upper hs hm
  have hc : 10*(4*(Roots.rounds s:ℝ)+2) + 20*((Δ:ℝ)*(⌈1/βR⌉₊:ℝ)) ≤
      (s:ℝ)^(0.002:ℝ) := by
    rw [← mul_assoc]
    exact coefficient_small hs
  have hg := combine (by positivity) (by positivity) (by positivity : 0 ≤ (s:ℝ)^(3.74:ℝ))
    (by positivity : 0 ≤ (t:ℝ)^(1.085:ℝ)) (by positivity) h₁ h₂ hc
  refine le_trans (le_trans (le_of_eq (by ring)) hg) ?_
  have hp : (1:ℝ) ≤ s := by exact_mod_cast Roots.one_le hs
  have hs' := zero_lt_one.trans_le hp
  have hm' : (s:ℝ)^400 ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m:ℝ) := (pow_pos hs' 400).trans_le hm'
  rw [show (0.012:ℝ) = 0.0026+0.0094 by norm_num,Real.rpow_add hmpos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (pullback_small hs) (by positivity)).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hm' (by norm_num : (0:ℝ) ≤ 0.0094))
  rw [← Real.rpow_add hs',← Real.rpow_add hs',← Real.rpow_natCast_mul hs'.le]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.Match -/
section

/-!
# Matching from two saved choices at each possible end

The second position determines the strands used by the activation.
Conflicts are defined once for all contacts, before choosing the even
set to match. The matching construction returns exactly the positions
needed by the simultaneous activation theorem.
-/

namespace Chvatal.V49.Collector

open Quant Marks Chvatal.Cells SimpleGraph

variable {V X S E Y : Type*} [Finite V] [Finite X] [Finite S] [Finite E] [Finite Y]
    {U : Set V} {G : SimpleGraph V} {H : SimpleGraph Y} {C : RetainedCells G H}
    {a m s : ℕ}

theorem matching
    (P : Positions U X S a (4*Roots.rounds s+2) (Roots.width m+1))
    (hs : t^60000 ≤ s) (hm : s^400 ≤ m)
    (ht : Power H 0 (1/4)) (he : Even (Nat.card Y))
    (hn : ∀ v, ((P.near v).ncard:ℝ) ≤ (s:ℝ)^(3.74:ℝ))
    (ho : ∀ i, Disjoint (P.strands i) C.Q)
    (z : X → Bool → U) (label : X → Bool → Y)
    (hz : ∀ u b, z u b ∈ P.possible u) (hi : ∀ u, Function.Injective (label u))
    (ha : ∀ u b, ∃ y ∈ C.mark (label u b), G.Adj (z u b).val y)
    (hk : ∀ i, ({u | ∃ b, label u b = i}.ncard : ℝ) ≤
      10*Δ*(s:ℝ)*((⌈1/βR⌉₊:ℝ)*(s:ℝ)^(3.74:ℝ)))
    (pos : E → X) (hp : ∀ u, ({v | pos v = u}.ncard:ℝ) ≤ (t:ℝ)^(1.085:ℝ)) :
    P.Compatible G C.Q pos ⌊(m:ℝ)^(0.012:ℝ)⌋₊ := by
  let O : ContactOffers C X S := {
    label := fun p ↦ label p.1 p.2
    distinct := hi
    x := P.x
    z := fun p ↦ (z p.1 p.2).val
    different := fun p ↦ P.different _ _ (hz p.1 p.2)
    available := fun p ↦ ha p.1 p.2
    strands := P.strands
    apart := P.apart
    outside := ho
    touch := fun p ↦ P.touch p.1 (z p.1 p.2)
    hasX := fun p ↦ P.hasX _ _ (hz p.1 p.2)
    hasZ := fun p ↦ P.hasZ _ _ (hz p.1 p.2) }
  have hr (i : S) : {u | i ∈ O.affected u}.ncard ≤
      (Roots.width m+1)*⌊(s:ℝ)^(3.74:ℝ)⌋₊ := by
    refine le_trans (Set.ncard_le_ncard ?_) (Access.cover (P.strands i) P.near (P.size i)
      (fun v _ ↦ Nat.le_floor (hn v)))
    intro u hu
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hu
    exact P.meets _ _ (hz u b) i hb
  obtain ⟨r,hr₀,hr₁,count,run⟩ := P.compatible O ht.tough he rfl z hz
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p ↦ P.count _ _ (hz p.1 p.2)) hr
    (fun i ↦ Nat.le_floor (hk i)) pos (fun u ↦ Nat.le_floor (hp u))
  refine ⟨r,hr₀,hr₁,fun v ↦ (count v).trans (Nat.le_floor ?_),run⟩
  push_cast
  refine le_trans ?_ (conflict_limit hs hm)
  exact mul_le_mul
    (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)))
    (Nat.floor_le (by positivity)) (by positivity) (by positivity)

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.Data -/
section

/-! # The hypotheses on one higher module -/

namespace Chvatal.V49.Collector

open Quant SimpleGraph

structure Data {V : Type*} [Finite V] (F J : SimpleGraph V) (R P Z : Set V) (s : ℕ) (c : ℝ) : Prop where
  sub : F ≤ J
  degree : ∀ x, (F.neighborSet x).ncard ≤ f
  disjoint : Disjoint R Z
  private_set : Disjoint (R ∪ Z) P
  marks : ∀ x, βR*f ≤ ((R ∩ F.neighborSet x).ncard : ℝ) ∧
    ((R ∩ F.neighborSet x).ncard : ℝ) ≤ 1.549*f/k
  targets : ∀ x, 0.3*f ≤ ((P ∩ F.neighborSet x).ncard : ℝ) ∧
    ((P ∩ F.neighborSet x).ncard : ℝ) ≤ 0.306*f
  connectors : ∀ x, 0.05591*f ≤ ((Z ∩ F.neighborSet x).ncard : ℝ) ∧
    ((Z ∩ F.neighborSet x).ncard : ℝ) ≤ 0.05631*f
  sparse : Cells.Universal J f (s ^ 100) γ
  power : Power (J.induce R) (1/4) c
  expansion : ∀ I : Set R, (J.induce R).IsIndepSet I →
    q * I.ncard ≤ (neighbors (J.induce R) I).ncard

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.LayerGeometry -/
section

/-!
# Covering a private-tree test by smaller balls

Project a walk between copies of vertices onto the access graph.
Its last segment followed by the extra steps allowed for a private
tree fits in one small ball. The possible centers come from the
shorter initial segment in the graph on copies.
-/

namespace Chvatal.V49.Collector

open Finset Arcs Quant Chvatal.V49.Private
open Chvatal.Cells (Access ell ell_power)
open scoped Classical

noncomputable section

variable {V E I : Type*} {s : ℕ}

def Geometry (s : ℕ) (B : I → Finset V) : Prop :=
  ∃ A D : V → Finset V, ∃ Z : I → Finset V,
    (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, v ∈ D u) ∧
    (∀ u, ((D u).card : ℝ) ≤ (s : ℝ) ^ (0.54 : ℝ)) ∧
    (∀ i, B i ⊆ (Z i).biUnion A) ∧
    ∀ i, ((Z i).card : ℝ) ≤ (s : ℝ) ^ (1.90 : ℝ)

def short (s : ℕ) := ⌊0.26 * ell g s⌋₊

def prefixLength (s : ℕ) := radius s - (short s - depth s)

private lemma split_radius (hs : t^60000 ≤ s) :
    depth s ≤ short s ∧ short s ≤ radius s ∧
    prefixLength s + (short s - depth s) = radius s := by
  have he : 0 ≤ ell g s := by linarith only [log_large hs]
  have h₁ : depth s ≤ short s := Nat.floor_mono (by linarith only [he])
  have h₂ : short s ≤ radius s := Nat.floor_mono (by linarith only [he])
  exact ⟨h₁,h₂,Nat.sub_add_cancel ((Nat.sub_le _ _).trans h₂)⟩

private lemma double_size (hs : t^60000 ≤ s) :
    step ^ (short s + short s) ≤ (s : ℝ) ^ (0.54 : ℝ) := by
  have hp : 0 < (g : ℝ) := by norm_num [g]
  have ht : (short s : ℝ) ≤ 0.26 * ell g s := Nat.floor_le (by linarith only [log_large hs])
  refine (pow_le_pow_left₀ (by norm_num [step,g]) step_bound _).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← ell_power (by decide : 1 < g) (Private.one_le hs),
    ← Real.rpow_mul hp.le,Nat.cast_add]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num [g]) (by linarith only [ht,log_large hs])

private lemma prefix_size (hs : t^60000 ≤ s) :
    2 * growth ^ prefixLength s ≤ (s : ℝ) ^ (1.90 : ℝ) := by
  have hp : 0 < (g : ℝ) := by norm_num [g]
  have hr : (radius s : ℝ) ≤ 2.132 * ell g s := Nat.floor_le (by linarith only [log_large hs])
  have ht : 0.26 * ell g s < (short s : ℝ)+1 := Nat.lt_floor_add_one _
  have ha : (depth s : ℝ) ≤ 0.0055 * ell g s := Nat.floor_le (by linarith only [log_large hs])
  obtain ⟨hd,_,he⟩ := split_radius hs
  have hh := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add,Nat.cast_sub hd] at hh
  have hu := pow_le_pow_left₀ (by norm_num [growth,g]) growth_bound (prefixLength s)
  refine (mul_le_mul ((by norm_num : (2:ℝ) ≤ 4).trans spare) hu
    (by unfold growth; positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
    ← ell_power (by decide : 1 < g) (Private.one_le hs),← Real.rpow_mul hp.le]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num [g])
    (by linarith only [hr,ht,ha,hh,log_large hs])

variable [Fintype E] (tail head : E → V)

private lemma project_step {x y : V ⊕ V} (h : y ∈ (copies tail head).step x) :
    project y ∈ (Access.ofArcs tail head).step (project x) := by
  rcases (mem_neighbors _ _ _ _).mp h with rfl | ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact (Access.ofArcs tail head).refl _
  · exact Access.arc_step tail head e
  · exact (Access.ofArcs tail head).symm _ _ (Access.arc_step tail head e)

private lemma project_ball {x y : V ⊕ V} {n : ℕ}
    (h : y ∈ (copies tail head).ball x n) :
    project y ∈ (Access.ofArcs tail head).ball (project x) n := by
  induction n generalizing y with
  | zero =>
    have he : y = x := mem_singleton.mp h
    exact he ▸ (Access.ofArcs tail head).center _ _
  | succ n ih =>
    obtain ⟨z,hz,hzy⟩ := (copies tail head).step_ball.mp h
    exact (Access.ofArcs tail head).step_ball.mpr ⟨_,ih hz,project_step _ _ hzy⟩

private lemma split_ball {U : Type*} (M : Access U) {x y : U} {m n : ℕ}
    (h : y ∈ M.ball x (m + n)) : ∃ z ∈ M.ball x m, y ∈ M.ball z n := by
  rw [M.add] at h
  exact mem_biUnion.mp h

theorem test_geometry (hs : t^60000 ≤ s)
    (hk : ∀ x n, (((copies tail head).ball x n).card : ℝ) ≤ 2 * growth ^ n)
    (hm : ∀ v, (((Access.ofArcs tail head).step v).card : ℝ) ≤ step) :
    Geometry s (test (copies tail head) (Access.ofArcs tail head) s) := by
  let K := copies tail head
  let M := Access.ofArcs tail head
  let Z (x) := (K.ball x (prefixLength s)).image project
  refine ⟨fun v ↦ M.ball v (short s),fun v ↦ M.ball v (short s + short s),Z,
    fun _ _ hu _ hv ↦ M.triangle (M.symmetric hu) hv,
    fun v ↦ (M.volume (by norm_num [step,g]) hm _ _).trans (double_size hs),?_,?_⟩
  · intro x v hv
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hd,_,he⟩ := split_radius hs
    change y ∈ K.ball x (radius s) at hy
    rw [← he] at hy
    obtain ⟨z,hz,hy⟩ := split_ball K hy
    refine mem_biUnion.mpr ⟨project z,mem_image_of_mem _ hz,?_⟩
    have hh := M.triangle (project_ball tail head hy) hv
    rwa [Nat.sub_add_cancel hd] at hh
  · intro x
    exact (Nat.cast_le.mpr card_image_le).trans ((hk x _).trans (prefix_size hs))

end

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.LayerAccess -/
section

/-!
# Keeping the geometry when choosing the tests

The same thinned lists determine the disjoint trees and the cover
of each test by small balls. We record both conclusions for one
choice of lists so the layer and the final allocation can use it.
-/

namespace Chvatal.V49.Collector

open Finset SimpleGraph Arcs Quant Chvatal.V49.Private
open Chvatal.Cells (Access Branching PrivateTrees)
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X P : Set V}
    {F : SimpleGraph X} {s : ℕ}

theorem access (hs : t^60000 ≤ s) (hsub : F ≤ G.induce X) (hP : P ⊆ X)
    (hd : ∀ v, ((F.neighborSet v).ncard : ℝ) ≤ 0.363 * f)
    (hl : ∀ v, 0.3 * f ≤ (((Subtype.val ⁻¹' P) ∩ F.neighborSet v).ncard : ℝ))
    (hsp : ∀ S : Finset X, S.card ≤ s ^ 100 →
      ((F.induce (↑S : Set X)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) :
    ∃ B : V ⊕ V → Finset V, Geometry s B ∧
      (∀ x, ((B x).card : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ)) ∧
      (∀ v, (#{x | v ∈ B x} : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) ∧
      ∀ Q ⊆ X, Disjoint Q P →
        (∀ x, ((Q ∩ ↑(B x)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) →
        PrivateTrees G Q P ((s : ℝ) ^ (0.0001 : ℝ)) := by
  obtain ⟨u,hu⟩ := Arcs.private_trees (R := fun _ : Unit ↦ Subtype.val ⁻¹' P)
    (by simp) (fun v _ ↦ hl v) hd hsp
  have hh : Chosen F P s u := hu
  let K := copies (source X) (dest u)
  let M := Access.ofArcs (source X) (dest u)
  have hk (x n) : ((K.ball x n).card : ℝ) ≤ 2 * growth ^ n :=
    copy_volume _ _ (out_count X) (in_count hh) x n
  have hm (v) : ((M.step v).card : ℝ) ≤ step := by
    apply Access.ofArcs_degree
    intro x
    rw [step,add_sub_cancel_right]
    exact total_count hh x
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast Private.one_le hs
  refine ⟨test K M s,test_geometry _ _ hs hk hm,test_size K M hs (fun x ↦ hk x _) hm,
    fun v ↦ (test_incidence K M hs (fun x ↦ hk x _) hm v).trans
      (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)),?_⟩
  intro Q hQ hdis hroot
  obtain ⟨child,hc⟩ := assignment (source X) (dest u) (X := X) (K := K) (M := M) hs
    (fun x ↦ hk x _) hm (copy_step _ _) enough (lifted_sparse hh) hroot
  let T : Branching G Q (parents M X Q s) P 2 := {
    child := child
    target := by
      intro i
      obtain ⟨e,_,he⟩ := hc i
      rw [← he]
      exact (hu.1 e).1
    adj := by
      intro i
      obtain ⟨e,he,he'⟩ := hc i
      rw [← he,← he']
      exact hsub (hu.1 e).2
    disjoint := hdis }
  have hball (q : Q) (n : ℕ) (x : V) (hx : T.Reach q n x) :
      x ∈ M.ball q.val n ∧ x ∈ X := by
    induction n generalizing x with
    | zero =>
      rw [show x = q.val from hx]
      exact ⟨M.center _ _,hQ q.property⟩
    | succ n ih =>
      obtain ⟨y,hy,i,rfl,rfl⟩ := hx
      obtain ⟨e,he,he'⟩ := hc i
      refine ⟨M.step_ball.mpr ⟨_,(ih _ hy).1,?_⟩,hP (T.target i)⟩
      change child i ∈ M.step i.1.val
      rw [← he,← he']
      exact Access.arc_step _ _ e
  refine ⟨fun q ↦ T.tree q (depth s),fun _ ↦ rfl,T.apart _,fun q ↦ T.contained q _,?_⟩
  intro q
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num : (0.0001:ℝ) ≤ 0.0001008))
    ((leaf_cost hs).trans (Nat.cast_le.mpr (T.leaves q ?_)))
  intro n hn x hx
  obtain ⟨hh,hX⟩ := hball q n x hx
  exact ⟨⟨q.val,q.property,M.ball_mono _ hn.le hh⟩,hX⟩

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.Access -/
section

/-!
For the private trees restrict the factor to the three sets in use.
The resulting degree cap is the sum of their three upper bounds.
-/

namespace Chvatal.V49.Collector.Data

open Quant SimpleGraph Finset
open Chvatal.Cells (PrivateTrees)
open scoped Classical

variable {V : Type*} [Fintype V] {F J : SimpleGraph V} {R P Z : Set V} {s : ℕ} {c : ℝ}
    (D : Data F J R P Z s c)

include D

theorem sparse_on (Y : Set V) (X : Set Y) (hx : X.ncard ≤ s^100)
    (H : SimpleGraph X) (hle : H ≤ (J.induce Y).induce X)
    (hdeg : ∀ x, (H.neighborSet x).ncard ≤ f) :
    (H.edgeSet.ncard : ℝ) ≤ γ*f*X.ncard := by
  let e : ↥X ↪ V := ⟨fun x => x.val.val, fun _ _ hh => Subtype.ext (Subtype.ext hh)⟩
  have he := D.sparse.mapped e H (fun _ _ ha => hle ha) hdeg (by rwa [Nat.card_coe_set_eq])
  rwa [Nat.card_coe_set_eq] at he

theorem geometry (hs : t^60000 ≤ s) :
    ∃ B : V ⊕ V → Finset V, Geometry s B ∧
      (∀ x, ((B x).card : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ)) ∧
      (∀ v, (#{x | v ∈ B x} : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) ∧
      ∀ Q ⊆ R ∪ Z,
        (∀ x, ((Q ∩ ↑(B x)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) →
        PrivateTrees J Q P ((s : ℝ) ^ (0.0001 : ℝ)) := by
  let Y := (R ∪ Z) ∪ P
  let H := F.induce Y
  have hsub : H ≤ J.induce Y := fun _ _ he ↦ D.sub he
  have hd (x : Y) : ((H.neighborSet x).ncard : ℝ) ≤ 0.363 * f := by
    have hh : Subtype.val '' H.neighborSet x ⊆
        ((R ∩ F.neighborSet x.val) ∪ (Z ∩ F.neighborSet x.val)) ∪
          (P ∩ F.neighborSet x.val) := by
      rintro _ ⟨y,hy,rfl⟩
      rcases y.property with (hr|hz)|hp
      · exact .inl (.inl ⟨hr,hy⟩)
      · exact .inl (.inr ⟨hz,hy⟩)
      · exact .inr ⟨hp,hy⟩
    have hc := (Set.ncard_le_ncard hh).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
    refine (Nat.cast_le.mpr hc).trans ?_
    push_cast
    have hm := (D.marks x.val).2
    have hz := (D.connectors x.val).2
    have ht := (D.targets x.val).2
    unfold k at hm
    unfold f at hm hz ht ⊢
    push_cast at hm hz ht ⊢
    linarith only [hm,hz,ht]
  have hl (x : Y) : 0.3 * f ≤ (((Subtype.val ⁻¹' P) ∩ H.neighborSet x).ncard : ℝ) := by
    have hh : (P ∩ F.neighborSet x.val) ⊆
        Subtype.val '' ((Subtype.val ⁻¹' P) ∩ H.neighborSet x) :=
      fun y hy ↦ ⟨⟨y,.inr hy.1⟩,⟨hy.1,hy.2⟩,rfl⟩
    exact (D.targets x.val).1.trans (Nat.cast_le.mpr
      ((Set.ncard_le_ncard hh).trans Set.ncard_image_le))
  have hsp (S : Finset Y) (hS : S.card ≤ s ^ 100) :
      ((H.induce (↑S : Set Y)).edgeSet.ncard : ℝ) ≤ γ * f * S.card := by
    have h₁ : (↑S : Set Y).ncard ≤ s^100 := by rwa [Set.ncard_coe_finset]
    have h₂ (x : (↑S : Set Y)) :
        ((H.induce (↑S : Set Y)).neighborSet x).ncard ≤ f := by
      let e : (↑S : Set Y) ↪ V := ⟨fun x => x.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
      have hh : e '' (H.induce (↑S : Set Y)).neighborSet x ⊆ F.neighborSet (e x) := by
        rintro _ ⟨y,hy,rfl⟩
        exact hy
      have hc := (Set.ncard_le_ncard hh).trans (D.degree _)
      rwa [Set.ncard_image_of_injective _ e.injective] at hc
    simpa only [Set.ncard_coe_finset] using
      D.sparse_on Y _ h₁ (H.induce (↑S : Set Y)) (fun _ _ h ↦ hsub h) h₂
  obtain ⟨B,hg,hb,hf,hq⟩ := access hs hsub (Set.subset_union_right (s := R ∪ Z)) hd hl hsp
  exact ⟨B,hg,hb,hf,fun Q hQ ↦ hq Q (hQ.trans Set.subset_union_left)
    (D.private_set.mono_left hQ)⟩

end Chvatal.V49.Collector.Data

end

/- Chvatal.V49.Collector.LayerBounds -/
section

/-!
# Numerical bounds for the graph on the marks

Use the degree cap 4γf in the local independence argument. The resulting
independent set suffices both for the projected spanning tree and for
the stronger expansion hypothesis of the cell cut estimates.
-/

namespace Chvatal.V49.Collector

open Quant Marks SimpleGraph Cuts
open scoped Classical

variable {V I : Type*} {s : ℕ}

def localScale : ℕ := 2720000000000

lemma layer_quota : (400000*(4*10^16)+2)*localScale ≤ q := by decide

lemma sigma_large (hs : t^60000 ≤ s) : (10 : ℝ)^220 ≤ σ s := by
  have ht : ↑(40 : ℕ) ≤ scale s := by push_cast; linarith only [scale_large hs]
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num [δ₀] : (1:ℝ) ≤ δ₀) ht
  rw [Real.rpow_natCast,scale_eq (Private.one_le hs)] at he
  unfold σ
  exact (le_div_iff₀ (by norm_num [Δ])).mpr (le_trans (by norm_num [Δ,δ₀]) he)

lemma size_large (hs : t^60000 ≤ s) : 10^220 ≤ ⌈σ s⌉₊ := by
  exact_mod_cast (sigma_large hs).trans (Nat.le_ceil _)

lemma layer_power {c : ℝ} (hs : t^60000 ≤ s) (hu : c ≤ 10^160) :
    σ s * c ≤ ((↑(⌈σ s⌉₊ ^ 20) : ℝ) ^ (1 / 4 : ℝ)) := by
  have hσ : (10:ℝ)^220 ≤ ⌈σ s⌉₊ := (sigma_large hs).trans (Nat.le_ceil _)
  have hσ' : 0 ≤ σ s := le_trans (by norm_num) (sigma_large hs)
  have hh : c ≤ (⌈σ s⌉₊ : ℝ) ^ 4 :=
    hu.trans ((le_trans (by norm_num) hσ).trans
      (le_self_pow₀ (le_trans (by norm_num) hσ) (by decide)))
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    show (↑(20:ℕ):ℝ) * (1/4) = ↑(5:ℕ) by norm_num,Real.rpow_natCast,pow_succ']
  exact (mul_le_mul_of_nonneg_left hh hσ').trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

lemma layer_sparse {H : SimpleGraph V} (hs : t^60000 ≤ s)
    (hsp : ∀ X : Set V, X.ncard ≤ s^100 → ∀ J : SimpleGraph X, J ≤ H.induce X →
      (∀ x, (J.neighborSet x).ncard ≤ f) → (J.edgeSet.ncard : ℝ) ≤ γ*f*X.ncard)
    (X : Set V) (hx : X.ncard ≤ ⌈σ s⌉₊ ^ 20)
    (J : SimpleGraph X) (hj : J ≤ H.induce X)
    (hd : ∀ x, (J.neighborSet x).ncard ≤ localScale) :
    4 * J.edgeSet.ncard ≤ localScale * X.ncard := by
  have hσ : ⌈σ s⌉₊ ≤ s := Nat.ceil_le.mpr
    (div_le_self (by positivity) (by norm_num [Δ]))
  have hl := hx.trans ((Nat.pow_le_pow_left hσ _).trans
    (Nat.pow_le_pow_right (Private.one_le hs) (by decide : 20 ≤ 100)))
  have hb := hsp X hl J hj (fun x ↦ (hd x).trans (by decide))
  have he : (localScale : ℝ) = 4 * (γ * f) := by norm_num [localScale,γ,f]
  have hw : 4 * (J.edgeSet.ncard : ℝ) ≤ (localScale : ℝ) * X.ncard := by
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  exact_mod_cast hw

lemma layer_independence [Finite V] {H : SimpleGraph V} (hs : t^60000 ≤ s)
    (hsp : ∀ X : Set V, X.ncard ≤ s^100 → ∀ J : SimpleGraph X, J ≤ H.induce X →
      (∀ x, (J.neighborSet x).ncard ≤ f) → (J.edgeSet.ncard : ℝ) ≤ γ*f*X.ncard) :
    LocalIndependence H localScale (⌈σ s⌉₊ ^ 20) :=
  Cells.local_independence (by decide) (layer_sparse hs hsp)

lemma Division.label_sizes [Fintype V] {G : SimpleGraph V} {R Z : Set V}
    {L : Paths G R Z} {B : I → Finset V} (A : Division L s B) (hs : t^60000 ≤ s) :
    Sizes A.label ⌈σ s⌉₊ (4*10^16) := by
  have h := A.sizes (Private.one_le hs)
  exact ⟨h.pos,by decide,h.lower,fun k ↦ (h.upper k).trans
    (Nat.mul_le_mul_right _ (by decide : ratio ≤ 4*10^16))⟩

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.Layer -/
section

/-!
# A spanning tree on the labels at the numerical scales

Block conflicts bound the degree of the tree. Geometric conflicts
keep the charges of different edges apart in each small ball. Covering
each prescribed test by such balls bounds the total charge there.
-/

namespace Chvatal.V49.Collector

open Quant Marks SimpleGraph Finset
open Chvatal.Cells (Projected projection)
open scoped Classical

variable {V I : Type*} {s : ℕ}

private lemma spare_factor (hs : t^60000 ≤ s) :
    25 * (3 * (Δ : ℝ)) ≤ (s : ℝ) ^ (0.001 : ℝ) := by
  rw [← scale_mul (V49.Private.one_le hs)]
  have he : ↑(2 : ℕ) ≤ scale s * (0.001:ℝ) := by
    push_cast
    linarith only [scale_large hs]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num [δ₀]) he)
  rw [Real.rpow_natCast]
  norm_num [Δ,δ₀]

private lemma separation (hs : t^60000 ≤ s) :
    μ₀ s * (s : ℝ) ^ (0.54 : ℝ) * (s : ℝ) ^ (0.3211 : ℝ) ≤ σ s / 25 := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast V49.Private.one_le hs
  have hp' := zero_lt_one.trans_le hp
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mu_small hs) (by positivity : 0 ≤ (s : ℝ) ^ (0.54 : ℝ)))
    (by positivity : 0 ≤ (s : ℝ) ^ (0.3211 : ℝ))
  refine hw.trans ?_
  unfold σ
  rw [div_div,le_div_iff₀ (by norm_num [Δ])]
  rw [mul_comm (3 * (Δ:ℝ)) 25]
  refine (mul_le_mul_of_nonneg_left (spare_factor hs) (by positivity)).trans ?_
  rw [← Real.rpow_add hp',← Real.rpow_add hp',← Real.rpow_add hp']
  exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num :
    (0.001:ℝ)+0.54+0.3211+0.001 ≤ 1)).trans_eq (Real.rpow_one _)

private lemma cover_cost (hs : t^60000 ≤ s) {n : ℕ}
    (hn : (n : ℝ) ≤ (s : ℝ) ^ (1.90 : ℝ)) :
    (n : ℝ) * (2 * μ₀ s) ≤ (s : ℝ) ^ (1.91 : ℝ) := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast V49.Private.one_le hs
  have hp' := zero_lt_one.trans_le hp
  have hμ : 0 ≤ μ₀ s := by
    have hh : 0 ≤ scale s := by linarith only [scale_large hs]
    unfold μ₀
    positivity
  have h₂ : (2:ℝ) ≤ (s : ℝ) ^ (0.001 : ℝ) :=
    le_trans (by norm_num [Δ]) (spare_factor hs)
  refine (mul_le_mul hn (mul_le_mul h₂ (mu_small hs) hμ (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hp',← Real.rpow_add hp']
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)

variable [Fintype V] {G : SimpleGraph V} {R Z : Set V} [Nonempty R]
    {L : Paths G R Z} {B : I → Finset V} {c : ℝ}

theorem Division.layer (A : Division L s B) (H : SimpleGraph R) (hs : t^60000 ≤ s)
    (hgeo : Geometry s B) (hpow : Power H (1/4) c) (hc : 0 < c) (hu : c ≤ 10^160)
    (hsp : ∀ X : Set R, X.ncard ≤ s^100 → ∀ J : SimpleGraph X, J ≤ H.induce X →
      (∀ x, (J.neighborSet x).ncard ≤ f) → (J.edgeSet.ncard : ℝ) ≤ γ*f*X.ncard)
    (hex : ∀ X : Set R, H.IsIndepSet X → q * X.ncard ≤ (neighbors H X).ncard) :
    ∃ T : Finset (Projected H A.label), (projection H A.label).IsForest T ∧
      (∀ i j, (projection H A.label).Linked T i j) ∧
      (∀ k, (Projected.incident T k).card ≤ 6030 * Δ^2) ∧
      ∀ i, ∑ e ∈ T, ∑ x ∈ e.ends, A.cost i x ≤ (s : ℝ) ^ (1.91 : ℝ) := by
  let _ : Nontrivial A.Label := A.nontrivial_labels
  obtain ⟨U,D,C,hd,hD,hcover,hc'⟩ := hgeo
  have hb : 200 ≤ σ s := le_trans (by norm_num) (sigma_large hs)
  have hμ : 0 ≤ μ₀ s := by
    have hh : 0 ≤ scale s := by linarith only [scale_large hs]
    unfold μ₀
    positivity
  obtain ⟨T,ht,hl,hdeg,hbill⟩ := Chvatal.Cells.layer (label := A.label)
    hpow (by decide : 0 < localScale) (by decide) (layer_sparse hs hsp) hex hc hb
    (layer_power hs hu) (fun k ↦ (A.fiber_bounds k).1) (fun k ↦ (A.fiber_bounds k).2)
    A.charge U D B C (by positivity) (by positivity) hμ hd hD A.charge_log A.charge_bound
    (separation hs) hcover (fun i ↦ cover_cost hs (hc' i))
  refine ⟨T,?_,hl,fun k ↦ (hdeg k).trans ?_,hbill⟩
  · convert ht using 1
  · decide

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.CellsSubdivide -/
section

/-!
# Subdividing a retained tree with the chosen connectors

For each retained edge the two endpoint marks determine a nonempty
set of used connectors. Selecting any one gives an injection on the
edges, since a connector determines both endpoints. Its owner is a
retained mark of that same tree.
-/

noncomputable section

namespace Chvatal.V49.Collector.Division

open SimpleGraph Finset Marks
open scoped Classical

variable {V I : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {s : ℕ}
    {L : Paths F R Z} {W : I → Finset V} (A : Division L s W)

def marks (X : Finset R) : Set V := Subtype.val '' (↑X : Set R)

def equiv (X : Finset R) : marks X ≃ X where
  toFun x := ⟨x.property.choose, x.property.choose_spec.1⟩
  invFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  left_inv x := Subtype.ext x.property.choose_spec.2
  right_inv x := Subtype.ext (Subtype.ext
    (show (⟨x.val.val, x.val, x.property, rfl⟩ : marks X).property.choose.val = x.val.val from
      (⟨x.val.val, x.val, x.property, rfl⟩ : marks X).property.choose_spec.2))

def ambientTree (X : Finset R) := (A.tree X).comap (equiv X)

theorem ambient_isTree {X : Finset R} {r : R} (h : A.centers.forest.Rooted X r) :
    (A.ambientTree X).IsTree :=
  (Iso.comap (equiv X) (A.tree X)).isTree_iff.mpr (A.centers.forest.isTree h)

theorem edge_index (X : Finset R) (e : (A.ambientTree X).edgeSet) :
    ∃ j : L.used,
      s(L.left j, L.right j) = Sym2.map (fun x => (equiv X x).val) e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact A.realizes (show (A.tree X).Adj (equiv X x) (equiv X y) from he)

def subdivide (X : Finset R) : (A.ambientTree X).edgeSet ↪ V where
  toFun e := (A.edge_index X e).choose.val.val
  inj' := by
    intro e f hef
    have hh : (A.edge_index X e).choose = (A.edge_index X f).choose :=
      Subtype.ext (Subtype.ext hef)
    have he := (A.edge_index X e).choose_spec
    rw [hh, (A.edge_index X f).choose_spec] at he
    exact Subtype.ext (Sym2.map.injective
      (Subtype.val_injective.comp (equiv X).injective) he.symm)

theorem subdivision_adj (X : Finset R) (e : (A.ambientTree X).edgeSet)
    (x : marks X) (hx : x ∈ e.val) : F.Adj x.val (A.subdivide X e) := by
  let j := (A.edge_index X e).choose
  have he : s(L.left j, L.right j) = Sym2.map (fun x => (equiv X x).val) e.val :=
    (A.edge_index X e).choose_spec
  have hm : (equiv X x).val ∈ s(L.left j, L.right j) :=
    he.symm ▸ Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have hv : (equiv X x).val.val = x.val := x.property.choose_spec.2
  change F.Adj x.val j.val.val
  rw [← hv]
  rcases Sym2.mem_iff.mp hm with hm | hm
  · rw [hm]
    exact L.first _
  · rw [hm]
    exact (L.second _).symm

theorem subdivision_owner (X : Finset R) {v : V}
    (hv : v ∈ marks X ∪ Set.range (A.subdivide X)) :
    ∃ x ∈ X, v ∈ L.block x := by
  rcases hv with ⟨x, hx, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨x, hx, mem_insert_self _ _⟩
  · let j := (A.edge_index X e).choose
    have he : s(L.left j, L.right j) = Sym2.map (fun x => (equiv X x).val) e.val :=
      (A.edge_index X e).choose_spec
    have hm : L.left j ∈ Sym2.map (fun x => (equiv X x).val) e.val :=
      he ▸ Sym2.mem_mk_left _ _
    obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
    have hx' : L.left j ∈ X := hx ▸ (equiv X x).property
    exact ⟨L.left j, hx', mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩

theorem subdivision_separate (hd : Disjoint R Z) (X : Finset R) :
    Disjoint (marks X) (Set.range (A.subdivide X)) := by
  refine hd.mono ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨e, rfl⟩
    exact (A.edge_index X e).choose.val.property

end Chvatal.V49.Collector.Division

end

end

/- Chvatal.V49.Collector.CellsRetain -/
section

/-!
# Retaining rooted paths in each cell

The starting marks are the sampled marks and all end marks of the
spanning tree on labels. Every cell contains at least one such mark.
The union of the paths up to the root is itself a rooted piece of
the original forest.
-/

noncomputable section

namespace Chvatal.V49.Collector.Division

open SimpleGraph Finset Marks
open scoped Classical

variable {V I : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {s : ℕ}
    {L : Paths F R Z} {W : I → Finset V} (A : Division L s W)

def kept (D X : Finset R) : Finset R :=
  X.filter fun x => ∃ y ∈ D, x ∈ A.path y

theorem kept_subset (D X : Finset R) : A.kept D X ⊆ X := filter_subset _ _

theorem kept_seed {D X : Finset R} {x : R} (hx : x ∈ D) (hx' : x ∈ X) :
    x ∈ A.kept D X :=
  mem_filter.mpr ⟨hx', x, hx, mem_filter.mpr ⟨A.cells.mem_part (mem_univ _), .refl⟩⟩

theorem kept_rooted {D X : Finset R} (hX : X ∈ A.cells.parts)
    (hD : ∃ y ∈ D, y ∈ X) : ∃ r, A.centers.forest.Rooted (A.kept D X) r := by
  obtain ⟨r, hr⟩ := A.rooted X hX
  obtain ⟨y, hy, hy'⟩ := hD
  have hp : r ∈ A.path y := by
    unfold path
    rw [A.cells.part_eq_of_mem hX hy']
    exact mem_filter.mpr ⟨hr.1, A.centers.forest.reaches hr hy'⟩
  refine ⟨r, mem_filter.mpr ⟨hr.1, y, hy, hp⟩, ?_⟩
  intro x hx hne
  obtain ⟨hx', z, hz, hxz⟩ := mem_filter.mp hx
  obtain ⟨hpar, hne'⟩ := hr.2 x hx' hne
  obtain ⟨hx'', hpath⟩ := mem_filter.mp hxz
  have he : A.cells.part z = X :=
    (A.cells.part_eq_of_mem (A.cells.part_mem.mpr (mem_univ z)) hx'').symm.trans
      (A.cells.part_eq_of_mem hX hx')
  refine ⟨mem_filter.mpr ⟨hpar, z, hz, ?_⟩, hne'⟩
  exact mem_filter.mpr ⟨he.symm ▸ hpar, hpath.tail ⟨hx'', rfl, hne'⟩⟩

theorem block_covered {D X : Finset R} {x : R} (hx : x ∈ A.kept D X) :
    L.block x ⊆ A.shallow.biUnion L.block ∪ D.biUnion A.charge := by
  obtain ⟨_, y, hy, hx'⟩ := mem_filter.mp hx
  intro v hv
  by_cases hs : x ∈ A.shallow
  · exact mem_union_left _ (mem_biUnion.mpr ⟨x, hs, hv⟩)
  · exact mem_union_right _
      (mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hx', hs⟩, hv⟩⟩)

theorem covered_by_starts {Q : Set V} {D : Finset R}
    (hdis : Disjoint R Z)
    (hQ : ∀ v ∈ Q, ∃ X, ∃ x ∈ A.kept D X, v ∈ L.block x) (i : I) :
    ((Q ∩ ↑(W i)).ncard : ℝ) ≤ (s : ℝ) ^ (1.9751 : ℝ) + ∑ x ∈ D, A.cost i x := by
  let T := A.shallow.biUnion L.block ∩ W i
  let U := (D.biUnion A.charge) ∩ W i
  have hsub : Q ∩ ↑(W i) ⊆ (↑(T ∪ U) : Set V) := by
    rintro v ⟨hv, hv'⟩
    obtain ⟨X, x, hx, hblock⟩ := hQ _ hv
    rcases mem_union.mp (A.block_covered hx hblock) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h, hv'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h, hv'⟩)
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hc
  refine (Nat.cast_le.mpr (hc.trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ?_ ?_
  · unfold T
    rw [← L.weight_sum hdis]
    exact A.weight i
  · unfold U
    rw [biUnion_inter]
    refine (Nat.cast_le.mpr card_biUnion_le).trans_eq ?_
    rw [Nat.cast_sum]
    rfl

end Chvatal.V49.Collector.Division

end

end

/- Chvatal.V49.Collector.CellsFixed -/
section

/-!
# From a set of starting marks to the fixed vertices

The retained rooted pieces give the subdivided trees used by the
two-choice matching theorem. Vertices of different cells stay disjoint
by uniqueness of the owner of each connector. The labels of the
starting marks give all edges needed by the matching.
-/

noncomputable section

namespace Chvatal.V49.Collector.Division

open SimpleGraph Finset Marks Quant
open Chvatal.Cells (Projected projection)
open Chvatal.Cells.Projected
open scoped Classical

variable {V I : Type*} [Fintype V] {F J : SimpleGraph V} {R Z : Set V} {s : ℕ}
    {L : Paths F R Z} {W : I → Finset V} (A : Division L s W)

def Starts (D : Finset R) (J : SimpleGraph V) (H : SimpleGraph A.Label) : Prop :=
  (∀ i : A.Label, ∃ y ∈ D, y ∈ i.val) ∧
  ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ D, ∃ y ∈ D, A.label x = i ∧ A.label y = j ∧ J.Adj x.val y.val

def retain {D : Finset R} {H : SimpleGraph A.Label}
    (hdis : Disjoint R Z) (hle : F ≤ J) (h : A.Starts D J H) : RetainedCells J H where
  mark i := marks (A.kept D i.val)
  tree i := A.ambientTree (A.kept D i.val)
  isTree i := A.ambient_isTree (A.kept_rooted i.property (h.1 i)).choose_spec
  conn i := A.subdivide (A.kept D i.val)
  separate _ := A.subdivision_separate hdis _
  adj _ e x hx := hle (A.subdivision_adj _ e x hx)
  disjoint := by
    intro i j hne
    refine Set.disjoint_left.mpr ?_
    intro v hi hj
    obtain ⟨x, hx, hx'⟩ := A.subdivision_owner _ hi
    obtain ⟨y, hy, hy'⟩ := A.subdivision_owner _ hj
    have he := L.block_unique hdis hx' hy'
    have h₁ : A.label x = i := A.label_iff.mpr (A.kept_subset _ _ hx)
    have h₂ : A.label y = j := A.label_iff.mpr (A.kept_subset _ _ hy)
    exact hne (h₁.symm.trans ((congrArg A.label he).trans h₂))
  link := by
    intro i j hij
    obtain ⟨x, hx, y, hy, hi, hj, ha⟩ := h.2 hij
    exact ⟨x.val, ⟨x, A.kept_seed hx (A.label_iff.mp hi), rfl⟩,
      y.val, ⟨y, A.kept_seed hy (A.label_iff.mp hj), rfl⟩, ha⟩

section

variable {A} {D : Finset R} {H : SimpleGraph A.Label} (hdis : Disjoint R Z)
    (hle : F ≤ J) (h : A.Starts D J H)

theorem retained_owner {v : V} (hv : v ∈ (A.retain hdis hle h).Q) :
    ∃ X, ∃ x ∈ A.kept D X, v ∈ L.block x := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact ⟨i.val, A.subdivision_owner _ hi⟩

theorem retained_subset : (A.retain hdis hle h).Q ⊆ R ∪ Z := by
  intro v hv
  obtain ⟨_, x, _, hx⟩ := retained_owner hdis hle h hv
  rcases mem_insert.mp hx with rfl | hx
  · exact Or.inl x.property
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact Or.inr i.val.property

theorem retained_even : Even (A.retain hdis hle h).Q.ncard :=
  (A.retain hdis hle h).even_Q A.even_labels

theorem retained_cost (i : I) :
    (((A.retain hdis hle h).Q ∩ ↑(W i)).ncard : ℝ) ≤
      (s : ℝ) ^ (1.9751 : ℝ) + ∑ x ∈ D, A.cost i x :=
  A.covered_by_starts hdis (fun _ => retained_owner hdis hle h) i

theorem retained_mark {x : R} (hx : x ∈ D) :
    x.val ∈ (A.retain hdis hle h).mark (A.label x) :=
  ⟨x, A.kept_seed hx (A.label_iff.mp rfl), rfl⟩

end

variable {A} {G : SimpleGraph R} {T : Finset (Projected G A.label)}

theorem start_marks [Nonempty R] (link : ∀ i j, (projection G A.label).Linked T i j)
    (hG : G ≤ J.induce R) (S : Finset R) :
    A.Starts (starts T S) J (augmented T S) := by
  let _ := A.nontrivial_labels
  constructor
  · intro i
    obtain ⟨x, hx, hi⟩ := meets T S link i
    exact ⟨x, hx, A.label_iff.mp hi⟩
  · intro i j h
    obtain ⟨x, hx, y, hy, hi, hj, ha⟩ := Chvatal.Cells.Projected.link T S h
    exact ⟨x, hx, y, hy, hi, hj, hG ha⟩

theorem start_cost (pay : ∀ i, ∑ e ∈ T, ∑ x ∈ e.ends, A.cost i x ≤ (s : ℝ) ^ (1.91 : ℝ))
    {S : Finset R} (i : I) (hS : ∑ x ∈ S, A.cost i x ≤ (s : ℝ) ^ (1.9751 : ℝ)) :
    ∑ x ∈ starts T S, A.cost i x ≤ (s : ℝ) ^ (1.9751 : ℝ) + (s : ℝ) ^ (1.91 : ℝ) :=
  (union_bound T S (w := A.cost i) (fun _ => Nat.cast_nonneg _)).trans (add_le_add hS (pay i))

private theorem scale_cost (ht : 100000 ≤ scale s) :
    (s : ℝ) ^ (1.9751 : ℝ) + ((s : ℝ) ^ (1.9751 : ℝ) + (s : ℝ) ^ (1.91 : ℝ)) ≤
      2 * (s : ℝ) ^ (1.9754 : ℝ) := by
  have hs : 1 ≤ s := by
    by_contra! h
    have he : s = 0 := by omega
    norm_num [he,scale] at ht
  have h : 2 ≤ (s : ℝ) ^ (0.0003 : ℝ) := by
    rw [← scale_mul hs]
    have he : 1 ≤ scale s * (0.0003 : ℝ) := by linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num [δ₀]) he)
    rw [Real.rpow_one]
    norm_num [δ₀]
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr (show 0 < s from hs)
  have h₁ := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ s by exact_mod_cast hs)
    (show (1.91 : ℝ) ≤ 1.9754 by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (1.9751 : ℝ))
  rw [← Real.rpow_add hp, show (0.0003 : ℝ) + 1.9751 = 1.9754 by norm_num] at h₂
  linarith

/-- The selected marks and the projected edges specify the retained
trees and determine the fixed set before the contacts are chosen. -/
theorem fixed_vertices [Nonempty R] (link : ∀ i j, (projection G A.label).Linked T i j)
    (pay : ∀ i, ∑ e ∈ T, ∑ x ∈ e.ends, A.cost i x ≤ (s : ℝ) ^ (1.91 : ℝ))
    (hle : F ≤ J) (hG : G ≤ J.induce R) (S : Finset R)
    (hS : ∀ i, ∑ x ∈ S, A.cost i x ≤ (s : ℝ) ^ (1.9751 : ℝ)) :
    ∃ C : RetainedCells J (augmented T S),
      Even C.Q.ncard ∧ C.Q ⊆ R ∪ Z ∧
      (∀ i, ((C.Q ∩ ↑(W i)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) ∧
      ∀ x ∈ S, x.val ∈ C.mark (A.label x) := by
  have hh := start_marks link hG S
  have hd := A.disjoint
  refine ⟨A.retain hd hle hh, retained_even hd hle hh, retained_subset hd hle hh,
    fun i => ?_, fun _ hx => retained_mark hd hle hh (subset_starts T S hx)⟩
  exact (retained_cost hd hle hh i).trans
    ((add_le_add le_rfl (start_cost pay i (hS i))).trans (scale_cost A.large))

end Chvatal.V49.Collector.Division

end

end

/- Chvatal.V49.Collector.LayerFinish -/
section

/-!
# Cell cuts and the retained vertices

Fix the tree and the cut tests before sampling. For any sample passing
the cuts, the augmented graph on labels is two-tough. If the selected
marks also obey the charge bounds, their retained cells give a fixed
even set in the host, with each selected mark at the required label.
-/

namespace Chvatal.V49.Collector.Division

open Quant Marks SimpleGraph Finset
open Chvatal.Cells (Projected projection)
open Chvatal.Cells.Projected
open scoped Classical

variable {V I : Type*} [Fintype V] {F J : SimpleGraph V} {R Z : Set V} [Nonempty R]
    {L : Paths F R Z} {B : I → Finset V} {s : ℕ} {c p : ℝ} (A : Division L s B)
    (H : SimpleGraph R) (hs : t^60000 ≤ s) (hgeo : Geometry s B)
    (hpow : Power H (1/4) c) (hc : 0 < c) (hu : c ≤ 10^160)
    (hsp : ∀ X : Set R, X.ncard ≤ s^100 → ∀ K : SimpleGraph X, K ≤ H.induce X →
      (∀ x, (K.neighborSet x).ncard ≤ f) → (K.edgeSet.ncard : ℝ) ≤ γ*f*X.ncard)
    (hex : ∀ X : Set R, H.IsIndepSet X → q * X.ncard ≤ (neighbors H X).ncard)
    (hle : F ≤ J) (hH : H ≤ J.induce R)
    (hp : 0 < p) (hp' : p ≤ 1) (hprob : 10^60 * (1 + Real.log ⌈σ s⌉₊) ≤ p^2 * ⌈σ s⌉₊)

include hs hgeo hpow hc hu hsp hex hprob

theorem layer_tests :
    ∃ T : Finset (Projected H A.label), (∀ i j, (projection H A.label).Linked T i j) ∧
      (∀ i, ∑ e ∈ T, ∑ x ∈ e.ends, A.cost i x ≤ (s : ℝ) ^ (1.91 : ℝ)) ∧
      ∃ W : Cuts.Tests R, Cuts.Events hp hp' ⌈σ s⌉₊ 2 W ∧
        ∀ D : Finset R, (∀ M ∈ W, p^2/2 * M.card ≤ ((Join.Sample.retain M D).card:ℝ)) →
          Power (augmented T D) 0 (1/4) := by
  let _ : Nontrivial A.Label := A.nontrivial_labels
  obtain ⟨T,_,ht,hdeg,hpay⟩ := A.layer H hs hgeo hpow hc hu hsp hex
  have hd (k) : ((skeleton T).neighborSet k).ncard ≤ 10^19 :=
    (Projected.degree T k).trans ((hdeg k).trans (by decide))
  obtain ⟨W,_,_,hw,hpower⟩ := CellCut.tests hp hp' (size_large hs) hprob
    (Projected.connected T ht) hd (A.label_sizes hs) hpow hc.le hu
    (layer_independence hs hsp) (by decide) hex layer_quota
  exact ⟨T,ht,hpay,W,hw,fun D ↦ hpower D (augmented T D) le_sup_left (represents T D)⟩

include hle hH in
theorem layer_finish :
    ∃ W : Cuts.Tests R, Cuts.Events hp hp' ⌈σ s⌉₊ 2 W ∧
      ∀ D : Finset R, (∀ M ∈ W, p^2/2 * M.card ≤ ((Join.Sample.retain M D).card:ℝ)) →
        (∀ i, ∑ x ∈ D, A.cost i x ≤ (s:ℝ) ^ (1.9751:ℝ)) →
        ∃ K : SimpleGraph A.Label, Power K 0 (1/4) ∧ ∃ C : RetainedCells J K,
          Even C.Q.ncard ∧ C.Q ⊆ R ∪ Z ∧
          (∀ i, ((C.Q ∩ ↑(B i)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) ∧
          ∀ x ∈ D, x.val ∈ C.mark (A.label x) := by
  obtain ⟨T,ht,hpay,W,hw,hpower⟩ := A.layer_tests H hs hgeo hpow hc hu hsp hex hp hp' hprob
  exact ⟨W,hw,fun D hcut hcost ↦ ⟨augmented T D,hpower D hcut,
    fixed_vertices ht hpay hle hH D hcost⟩⟩

end Chvatal.V49.Collector.Division

end

/- Chvatal.V49.Collector.SampleScale -/
section

/-! # The sampling margins for cuts, lists and weights -/

namespace Chvatal.V49.Collector.Sample

open Join.Sample Cells
open Cells.Draw (value value_small)

noncomputable def probability (s : ℝ) := s ^ (-0.49 : ℝ)

variable {s : ℝ} (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))

include hs in
theorem probability_bounds : 0 < probability s ∧ probability s ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _,
    Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)⟩

include hs h

theorem rate_bounds :
    s ^ (-0.981 : ℝ) ≤ rate (probability s) ∧ rate (probability s) ≤ s ^ (-0.98 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  unfold rate probability
  rw [← Real.rpow_mul_natCast hp.le, show (-0.49 : ℝ) * ((2 : ℕ) : ℝ) = -0.98 by norm_num]
  have hg := gap hs h (show (-0.981 : ℝ) + 0.0001 ≤ -0.98 by norm_num)
  constructor <;> linarith [Real.rpow_nonneg hp.le (-0.981 : ℝ)]

theorem charge_small {l n : ℝ} (hl : l ≤ s ^ (121 : ℝ)) (hn : n ≤ s ^ (121 : ℝ)) :
    l * value s + n * value s ≤ rate (probability s) / 8 := by
  have hp := zero_lt_one.trans_le hs
  have he := value_small hs h
  have hx : 0 ≤ value s := (Real.exp_pos _).le
  refine (add_le_add (mul_le_mul hl he.1 hx (by positivity))
    (mul_le_mul hn he.1 hx (by positivity))).trans ?_
  rw [← Real.rpow_add hp]
  have hh : 1000000 * s ^ ((121 : ℝ) + -200) ≤ rate (probability s) :=
    (gap hs h (u := 121 + -200) (v := -0.981) (by norm_num)).trans (rate_bounds hs h).1
  rw [← two_mul, le_div_iff₀ (by norm_num), mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) * 8 ≤ 1000000)
    (Real.rpow_nonneg hp.le _)).trans hh

omit hs h in
private theorem exp_one : Real.exp 1 ≤ 4 := by
  have hh : Real.exp (1 / 2) ≤ 2 := by
    have he := Real.add_one_le_exp (-(1 / 2))
    rw [Real.exp_neg] at he
    refine le_of_mul_le_mul_right ?_ (show 0 < (Real.exp (1 / 2))⁻¹ by positivity)
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne']
    linarith
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2)]

theorem weighted_small {z n : ℝ} (hz : z ≤ s ^ (2.4648 : ℝ)) (hn : n ≤ s ^ (2.4648 : ℝ)) :
    Real.exp (((Real.exp 1 - 1) * (probability s * z) - s ^ (1.9751 : ℝ)) /
      s ^ (0.001 : ℝ)) ≤ value s * Real.exp (-2 * (n * (rate (probability s) / 4))) := by
  have hp := zero_lt_one.trans_le hs
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hx := (probability_bounds hs).1
  have hw : (Real.exp 1 - 1) * (probability s * z) ≤ 3 * s ^ (1.9748 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hx.le) he).trans ?_
    unfold probability
    rw [← Real.rpow_add hp, show (-0.49 : ℝ) + 2.4648 = 1.9748 by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith [exp_one]) (by positivity)
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul hn (rate_bounds hs h).2 (rate_pos hx).le (by positivity))
    (Real.rpow_nonneg hp.le (0.001 : ℝ))
  rw [← Real.rpow_add hp, ← Real.rpow_add hp] at hc
  have hg := gap hs h (show (0.0045 : ℝ) + 0.001 + 0.0001 ≤ 1.9751 by norm_num)
  rw [Real.rpow_add hp] at hg
  unfold value
  rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  linarith only [hw, hc, hg, Real.rpow_nonneg hp.le (1.9751 : ℝ),
    gap hs h (show (1.9748 : ℝ) + 0.0001 ≤ 1.9751 by norm_num),
    gap hs h (show (2.4648 : ℝ) + -0.98 + 0.001 + 0.0001 ≤ 1.9751 by norm_num)]

theorem list_small {n : ℝ} (hl : s ^ (0.496:ℝ) ≤ n) (hu : n ≤ s ^ (0.5:ℝ)) :
    n * (rate (probability s) / 4) ≤ 1 / 4 ∧
    Real.exp (-probability s * n) ≤ value s / 2 := by
  have hp := zero_lt_one.trans_le hs
  have hx := (probability_bounds hs).1
  constructor
  · have hh := mul_le_mul hu (rate_bounds hs h).2 (rate_pos hx).le (by positivity)
    rw [← Real.rpow_add hp] at hh
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (hh.trans (Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num))) (by norm_num)
  have he := mul_le_mul_of_nonneg_left hl hx.le
  unfold probability at he ⊢
  rw [← Real.rpow_add hp] at he
  have hh := gap hs h (show (0.0045:ℝ)+0.0001 ≤ -0.49+0.496 by norm_num)
  have ht := Real.one_le_rpow hs (by norm_num : (0:ℝ) ≤ 0.0045)
  rw [le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
    (Real.exp_pos _).le).trans ?_
  unfold value
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [he,hh,ht]

end Chvatal.V49.Collector.Sample

end

/- Chvatal.V49.Collector.SampleBound -/
section

/-! # The cut estimate and the two list sizes at the same scale -/

namespace Chvatal.V49.Collector.Sample

open Quant Marks Chvatal.Cells

noncomputable section

def halfSize (s : ℕ) := ⌈(s:ℝ)^(0.496:ℝ)⌉₊
def copies := ⌈1/βR⌉₊

lemma copies_eq : copies = 8750000000 := by
  norm_num [copies,βR,k]

variable {s : ℕ} (hs : t^60000 ≤ s)

include hs

lemma big : (10:ℝ)^70 ≤ (s:ℝ)^(0.0001:ℝ) := by
  rw [← scale_mul (Private.one_le hs)]
  have he : ↑(10:ℕ) ≤ Marks.scale s * (0.0001:ℝ) := by push_cast; linarith only [scale_large hs]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num [δ₀]) he)
  rw [Real.rpow_natCast]
  norm_num [δ₀]

lemma standard : 1000000 ≤ (s:ℝ)^(0.0001:ℝ) := le_trans (by norm_num) (big hs)

lemma half_size : 2 * (halfSize s : ℝ) ≤ (s:ℝ)^(0.5:ℝ) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast Private.one_le hs
  have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (s:ℝ)^(0.496:ℝ))).le
  unfold halfSize
  linarith only [h, Real.one_le_rpow hs' (by norm_num : (0:ℝ) ≤ 0.496),
    gap hs' (standard hs) (show (0.496:ℝ)+0.0001 ≤ 0.5 by norm_num)]

lemma enough : (↑(2 * halfSize s * (10 * Δ * s * copies)) : ℝ) ≤ (s:ℝ)^(1.53:ℝ) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast Private.one_le hs
  have hp := zero_lt_one.trans_le hs'
  have he : 10 * (Δ:ℝ) * copies ≤ (s:ℝ)^(0.0001:ℝ) :=
    le_trans (by norm_num [Δ,copies_eq]) (big hs)
  push_cast
  rw [mul_right_comm _ (s:ℝ) (copies:ℝ)]
  refine (mul_le_mul (half_size hs) (mul_le_mul_of_nonneg_right he hp.le)
    (by positivity) (by positivity)).trans ?_
  conv_lhs => arg 2; arg 2; rw [← Real.rpow_one (s:ℝ)]
  rw [← Real.rpow_add hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)

lemma list_incidence :
    (↑(copies * ⌊(s:ℝ)^(3.74:ℝ)⌋₊ * 2) : ℝ) ≤ (s:ℝ)^(121:ℝ) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast Private.one_le hs
  have he : (copies:ℝ)*2 ≤ (s:ℝ)^(0.0001:ℝ) :=
    le_trans (by norm_num [copies_eq]) (big hs)
  push_cast
  rw [mul_right_comm]
  refine (mul_le_mul he (Nat.floor_le (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hs')]
  exact Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)

lemma cut_margin :
    10^60 * (1 + Real.log ⌈σ s⌉₊) ≤ probability s ^ 2 * ⌈σ s⌉₊ := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast Private.one_le hs
  have hp := zero_lt_one.trans_le hs'
  have hb : ⌈σ s⌉₊ ≤ s := Nat.ceil_le.mpr
    (div_le_self hp.le (by norm_num [Δ]))
  have h₀ : 0 < (⌈σ s⌉₊:ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (size_large hs)
  have he : 1 + Real.log ⌈σ s⌉₊ ≤ 10000 * (s:ℝ)^(0.0001:ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    linarith only [Real.log_le_log h₀ (Nat.cast_le.mpr hb),
      Real.add_one_le_exp (Real.log s * 0.0001)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 10^60)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _)))
  unfold probability σ
  rw [← Real.rpow_mul_natCast hp.le,← mul_div_assoc,le_div_iff₀ (by norm_num [Δ])]
  have hw : (10:ℝ)^60 * 10000 * (3 * (Δ:ℝ)) ≤ (s:ℝ)^(0.0002:ℝ) := by
    have hh := mul_self_le_mul_self (by norm_num) (big hs)
    rw [← Real.rpow_add hp,show (0.0001:ℝ)+0.0001=0.0002 by norm_num] at hh
    exact le_trans (by norm_num [Δ]) hh
  rw [← mul_assoc ((10:ℝ)^60) 10000, mul_right_comm _ _ (3*(Δ:ℝ))]
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (s:ℝ)^(0.0001:ℝ))).trans ?_
  conv_rhs => arg 2; rw [← Real.rpow_one (s:ℝ)]
  rw [← Real.rpow_add hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)

end

end Chvatal.V49.Collector.Sample

end

/- Chvatal.V49.Collector.Lists -/
section

/-!
# Two lists per position

Apply the bounded multiplicity assignment once to all possible second
positions. Split each resulting list according to the first coordinate
of a pair. Any two hits in opposite parts have different labels.
-/

namespace Chvatal.V49.Collector

open Quant Marks SimpleGraph LocalLemma Finset Sample
open Chvatal.Cells (Positions)
open scoped Classical

variable {V X Y S : Type*} [Fintype V] [Fintype X] [Finite Y]
    {F : SimpleGraph V} {R U : Set V} {s a b l : ℕ}

theorem lists (P : Positions U X S a b l) (cell : R → Y) (hs : t^60000 ≤ s)
    (hdeg : ∀ r ∈ R, (F.neighborSet r).ncard ≤ f)
    (hl : ∀ u ∈ U, βR*f ≤ ((R ∩ F.neighborSet u).ncard : ℝ))
    (hsize : ∀ i, {r | cell r = i}.ncard ≤ 10 * Δ * s)
    (ho : ∀ x, (s:ℝ)^(1.53:ℝ) ≤ ((P.possible x).ncard:ℝ))
    (hn : ∀ v, ((P.near v).ncard:ℝ) ≤ (s:ℝ)^(3.74:ℝ)) :
    ∃ B : X × Bool → Finset R,
      (∀ i, (B i).card = halfSize s) ∧
      (∀ v, ((testsAt B v).card : ℝ) ≤ (s:ℝ)^(121:ℝ)) ∧
      ∀ D : Finset R, (∀ i, ∃ v ∈ B i, v ∈ D) →
        ∃ (z : X → Bool → U) (r : X → Bool → R),
          (∀ x i, z x i ∈ P.possible x) ∧
          (∀ x, Function.Injective fun i ↦ cell (r x i)) ∧
          (∀ x i, r x i ∈ D ∧ F.Adj (z x i).val (r x i).val) ∧
          (∀ i, ({x | ∃ b, cell (r x b) = i}.ncard : ℝ) ≤
            10*Δ*(s:ℝ)*((⌈1/βR⌉₊:ℝ)*(s:ℝ)^(3.74:ℝ))) := by
  have ha (u) (hu : u ∈ U) : f ≤ (R ∩ F.neighborSet u).ncard * copies := by
    have hh := hl u hu
    rw [copies_eq]
    norm_num [βR,k,f] at hh
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    norm_num [f]
    linarith only [hh]
  have hpos : 0 < 10 * Δ * s * copies := by
    rw [copies_eq]
    have := Private.one_le hs
    have : 0 < Δ := by decide
    positivity
  have hc (z : U) : {x | z ∈ P.possible x}.ncard ≤ ⌊(s:ℝ)^(3.74:ℝ)⌋₊ :=
    Nat.le_floor ((Nat.cast_le.mpr (Set.ncard_le_ncard
      (fun x hx ↦ P.reaches x z hx))).trans (hn _))
  obtain ⟨assign,z,hadj,_,hz,hi,hfreq,hcell⟩ :=
    prepareMarkLists U R cell P.possible (by decide : 0 < f) hdeg ha hsize hpos
      (fun x ↦ Nat.cast_le.mp ((enough hs).trans (ho x))) hc
  let e : Bool × Fin (halfSize s) ≃ Fin (2*halfSize s) := Fintype.equivFinOfCardEq (by simp)
  let pick (i : X × Bool) : Fin (halfSize s) ↪ R :=
    ⟨fun j ↦ assign (z i.1 (e (i.2,j))), by
      intro j k he
      exact congrArg Prod.snd (e.injective (hi i.1 (congrArg cell he)))⟩
  let B (i) := univ.map (pick i)
  refine ⟨B,fun i ↦ by simp [B],?_,?_⟩
  · intro v
    let T := {x | ∃ j, assign (z x j) = v}
    have hsub : (↑(testsAt B v) : Set (X × Bool)) ⊆ T ×ˢ Set.univ := by
      intro i hi
      obtain ⟨j,_,hj⟩ := mem_map.mp (mem_filter.mp hi).2
      exact ⟨⟨e (i.2,j),hj⟩,Set.mem_univ _⟩
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset,Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,
      Fintype.card_bool] at hh
    exact (Nat.cast_le.mpr (hh.trans (Nat.mul_le_mul_right _ (hfreq v)))).trans
      (list_incidence hs)
  intro D hit
  have sel (i) : ∃ j, pick i j ∈ D := by
    obtain ⟨v,hv,hd⟩ := hit i
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact ⟨j,hd⟩
  choose j hj using sel
  let idx (x : X) (b : Bool) := e (b,j (x,b))
  refine ⟨fun x b ↦ z x (idx x b),fun x b ↦ assign (z x (idx x b)),
    fun x b ↦ hz _ _,?_,fun x b ↦ ⟨hj (x,b),hadj _⟩,?_⟩
  · intro x i k he
    exact congrArg Prod.fst (e.injective (hi x he))
  · intro i
    have hh : {x | ∃ b, cell (assign (z x (idx x b))) = i}.ncard ≤
        10 * Δ * s * (copies * ⌊(s:ℝ)^(3.74:ℝ)⌋₊) := by
      refine (Set.ncard_le_ncard ?_).trans (hcell i)
      rintro x ⟨b,hb⟩
      exact ⟨idx x b,hb⟩
    refine (Nat.cast_le.mpr hh).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity)) (by positivity)) (by positivity)

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.Sample -/
section

/-!
Each position has two disjoint lists of labels. It suffices to hit each
list once. The empty-list probability involves p, whereas the tests on
edges involve its square.
-/

noncomputable section

namespace Chvatal.V49.Collector.Sample

open Finset LocalLemma Cells Join.Sample
open scoped Classical

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    {p a t x m : ℝ} {k : ℕ} {W : Cuts.Tests V}

def cuts {hp : 0 < p} {hp' : p ≤ 1} (h : Cuts.Events hp hp' k 2 W) : Tests V ↥W where
  scope := Cuts.scope W
  bad := Cuts.bad p W
  value := Cuts.fee p W
  uses := h.depends
  nonneg _ := (Real.exp_pos _).le
  small := h.half

theorem cuts_valid {hp : 0 < p} {hp' : p ≤ 1} (h : Cuts.Events hp hp' k 2 W) :
    (cuts h).Valid (coins V hp hp') (rate p / 4) := by
  intro i
  refine (h.probability i).trans ?_
  simp only [cuts, Cuts.fee, ← Real.exp_add, Real.exp_le_exp]
  linarith

def emptyTests (E : I → Finset V) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) : Tests V I where
  scope := E
  bad j := prescribed (E j) (fun _ => false)
  value _ := x
  uses _ := prescribed_depends _ _
  nonneg _ := hx
  small _ := hx'

omit [Fintype V] in
theorem emptyTests_charge (S : I → Finset V) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (v : V) :
    (emptyTests S x hx hx').charge v = ((testsAt S v).card : ℝ) * x := by
  change (∑ _ ∈ testsAt S v, x) = _
  rw [sum_const, nsmul_eq_mul]

omit [Fintype I] in
theorem empty_valid (E : I → Finset V) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) {a : ℝ}
    (hc : ∀ j, (E j).card * a ≤ (1 : ℝ) / 4)
    (he : ∀ j, Real.exp (-p * (E j).card) ≤ x / 2) :
    (emptyTests E x hx hx').Valid (coins V hp hp') a := by
  intro j
  change (coins V hp hp').law.prob (prescribed (E j) (fun _ => false)) ≤
    x * Real.exp (-2 * ((E j).card * a))
  rw [ProductLaw.prob_prescribed]
  change (∏ _ ∈ E j, (1 - p)) ≤ _
  rw [prod_const]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hp')
    (show 1 - p ≤ Real.exp (-p) by linarith [Real.add_one_le_exp (-p)]) _).trans ?_
  rw [← Real.exp_nat_mul, mul_comm]
  refine (he j).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by
    linarith [hc j, Real.add_one_le_exp (-2 * ((E j).card * a))]) hx

theorem simultaneous (hp : 0 < p) (hp' : p ≤ 1) (h : Cuts.Events hp hp' k 2 W)
    (S : I → Finset V) (w : J → V → ℝ) (hm : 0 < m)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hS : ∀ i, (S i).card * (rate p / 4) ≤ 1 / 4)
    (hc : ∀ i, Real.exp (-p * (S i).card) ≤ x / 2)
    (hw : ∀ i v, 0 ≤ w i v) (hw' : ∀ i v, w i v ≤ m)
    (he : ∀ i, Real.exp (((Real.exp 1 - 1) * (p * ∑ v, w i v) - t) / m) ≤
      x * Real.exp (-2 * ((Cells.support (w i)).card * (rate p / 4))))
    (ha : ∀ v, ((testsAt S v).card : ℝ) * x +
      ((univ.filter fun i => w i v ≠ 0).card : ℝ) * x ≤ rate p / 8) :
    ∃ U : Finset V,
      (∀ M ∈ W, p ^ 2 / 2 * M.card ≤ ((retain M U).card : ℝ)) ∧
      (∀ i, ∃ v ∈ S i, v ∈ U) ∧ ∀ i, ∑ v ∈ U, w i v ≤ t := by
  let D := coins V hp hp'
  let A := cuts h
  let B := emptyTests S x hx hx'
  let C := weightTests w t x hx hx'
  let F := A.join (B.join C)
  have hv : F.Valid D (rate p / 4) :=
    Tests.valid_join _ _ _ (cuts_valid h)
      (Tests.valid_join _ _ _ (empty_valid S hp hp' hx hx' hS hc)
        (Draw.weights_valid w hp hp' hm hx hx' hw hw' he))
  have hi (v : V) : F.charge v ≤ rate p / 4 := by
    unfold F B C
    rw [Tests.charge_join, Tests.charge_join, emptyTests_charge, weight_charge]
    exact (add_le_add ((h.small v).trans h.usable) (ha v)).trans_eq (by ring)
  obtain ⟨u, hu⟩ := D.law.nonempty_of_pos (D.of_uniform_incidence F.uses F.nonneg F.small hi hv)
  refine ⟨Join.Sample.selected univ u, ?_, ?_, ?_⟩
  · intro M hM
    exact le_of_not_gt (hu (.inl ⟨M, hM⟩) (mem_univ _))
  · intro i
    by_contra! hmiss
    apply hu (.inr (.inl i)) (mem_univ _)
    intro v hv
    exact Bool.eq_false_iff.mpr fun he => hmiss v hv (mem_filter.mpr ⟨mem_univ _, he⟩)
  · intro i
    have hh : Cells.selected (w i) u < t := lt_of_not_ge (hu (.inr (.inr i)) (mem_univ _))
    simpa only [Join.Sample.selected, Cells.selected, sum_filter] using hh.le

end Chvatal.V49.Collector.Sample

end
end

/- Chvatal.V49.Collector.Draw -/
section

/-! # Simultaneous sampling with the cost of the retained subtrees -/

namespace Chvatal.V49.Collector.Division

open Quant Marks SimpleGraph LocalLemma Finset Join.Sample
open Chvatal.Cells (support)
open scoped Classical

variable {V I X : Type*} [Fintype V] [Fintype I] [Fintype X] {F : SimpleGraph V}
    {R Z : Set V} {L : Paths F R Z} {B : I → Finset V} {s : ℕ} (A : Division L s B)

omit [Fintype I] in
theorem weight_support (i : I) :
    ((Cells.support (A.cost i)).card : ℝ) ≤ ∑ x, A.cost i x := by
  let T := Cells.support (A.cost i)
  have he : (T.card : ℝ) = ∑ _ ∈ T, (1 : ℝ) := by simp
  refine he.le.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ T) (fun _ _ _ => Nat.cast_nonneg _)))
  intro x hx
  have hh : A.cost i x ≠ 0 := (mem_filter.mp hx).2
  unfold cost at hh ⊢
  have hm := Nat.pos_of_ne_zero (show (A.charge x ∩ B i).card ≠ 0 from
    fun h => hh (by rw [h, Nat.cast_zero]))
  exact_mod_cast hm

theorem weight_incidence (hs : 1 ≤ s)
    (hcharge : ∀ x, ((A.charge x).card : ℝ) ≤ (s : ℝ) ^ (0.001 : ℝ))
    (hball : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) (x : R) :
    ((univ.filter fun i => A.cost i x ≠ 0).card : ℝ) ≤ (s : ℝ) ^ (121 : ℝ) := by
  let H := fun v => univ.filter fun i => v ∈ B i
  have hsub : (univ.filter fun i => A.cost i x ≠ 0) ⊆ (A.charge x).biUnion H := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have hm : 0 < (A.charge x ∩ B i).card :=
      Nat.pos_of_ne_zero (fun h => hh (by simp [cost, h]))
    obtain ⟨v, hv⟩ := card_pos.mp hm
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr
      ⟨mem_univ _, (mem_inter.mp hv).2⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun v _ => hball v)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hcharge x) (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) (by norm_num)

theorem draw (hs : t^60000 ≤ s)
    (hb : ∀ i, ((B i).card : ℝ) ≤ (s:ℝ)^(2.1436:ℝ))
    (hf : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s:ℝ)^(2.1437:ℝ))
    {W : Cuts.Tests R} {hp : 0 < Sample.probability s} {hp' : Sample.probability s ≤ 1}
    (hw : Cuts.Events hp hp' ⌈σ s⌉₊ 2 W)
    (S : X → Finset R) (hsize : ∀ x, (S x).card = Sample.halfSize s)
    (hfreq : ∀ v, ((testsAt S v).card : ℝ) ≤ (s:ℝ)^(121:ℝ)) :
    ∃ D : Finset R,
      (∀ M ∈ W, Sample.probability s ^ 2 / 2 * M.card ≤ ((Join.Sample.retain M D).card : ℝ)) ∧
      (∀ x, ∃ v ∈ S x, v ∈ D) ∧ ∀ i, ∑ v ∈ D, A.cost i v ≤ (s:ℝ)^(1.9751:ℝ) := by
  have hn := Private.one_le hs
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hn
  have hx := Sample.standard hs
  have hh (i : X) := Sample.list_small hs' hx (n := (S i).card)
    (by rw [hsize]; exact Nat.le_ceil _) (by
      rw [hsize]
      linarith only [Sample.half_size hs,Nat.cast_nonneg (α := ℝ) (Sample.halfSize s)])
  have hu (x) := (A.charge_log x).trans (mu_small hs)
  have hc (i) := A.cost_bound ((hb i).trans
    (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num : (2.1436:ℝ) ≤ 2.1437)))
  refine Sample.simultaneous (m := (s:ℝ)^(0.001:ℝ)) hp hp' hw S A.cost (by positivity)
    (Real.exp_pos _).le (Chvatal.Cells.Draw.value_small hs' hx).2
    (fun i ↦ (hh i).1) (fun i ↦ (hh i).2) (fun _ _ ↦ Nat.cast_nonneg _) ?_ ?_ ?_
  · intro i x
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hu x)
  · intro i
    exact Sample.weighted_small hs' hx (hc i) ((A.weight_support i).trans (hc i))
  · intro v
    exact Sample.charge_small hs' hx (hfreq v) (A.weight_incidence hn hu hf v)

end Chvatal.V49.Collector.Division

end

/- Chvatal.V49.Collector.MatchRoots -/
section

/-!
# Using the conflict bound with a numerical strand plan

For a fixed family of possible contacts use the plan's assignment
to ends. After choosing an even conflict-free subset, the matching
picks positions and the plan simultaneously activates those choices.
-/

namespace Chvatal.V49.Collector

open Quant Marks SimpleGraph Strands

variable {V Y E : Type*} [Finite V] [Finite Y] [Finite E] {G F : SimpleGraph V}
    {H : SimpleGraph Y} {C : RetainedCells G H} {A W Q : Set V} {s m : ℕ}

theorem matching_prepared (P : Roots.Prepared G F A W m s)
    (hs : t^60000 ≤ s) (hm : s^400 ≤ m)
    (ht : Power H 0 (1/4)) (he : Even (Nat.card Y))
    (ho : Disjoint (A ∪ W) C.Q)
    (z : A → Bool → P.plan.U) (label : A → Bool → Y)
    (hz : ∀ u b, (z u b).val ∈ P.plan.options u) (hi : ∀ u, Function.Injective (label u))
    (ha : ∀ u b, ∃ y ∈ C.mark (label u b), G.Adj (z u b).val y)
    (hk : ∀ i, ({u | ∃ b, label u b = i}.ncard : ℝ) ≤
      10*Δ*(s:ℝ)*((⌈1/βR⌉₊:ℝ)*(s:ℝ)^(3.74:ℝ)))
    (e : E ↪ V) :
    P.plan.positions.Compatible G C.Q (fun v ↦ P.plan.atContact (e v)) ⌊(m:ℝ)^(0.012:ℝ)⌋₊ :=
  matching P.plan.positions hs hm ht he P.incidence (P.plan.positions_away ho)
    z label hz hi ha hk _ (P.contact_load e)

omit [Finite E] in
theorem matched (P : Roots.Prepared G F A W m s) (pos : E → A)
    (hc : P.plan.positions.Compatible G Q pos ⌊(m:ℝ)^(0.012:ℝ)⌋₊) :
    ∃ r : E → E → Prop, (∀ v, r v v) ∧ (∀ ⦃v w⦄, r v w → r w v) ∧
      (∀ v, ({w | r v w}.ncard : ℝ) ≤ (m:ℝ)^(0.012:ℝ)) ∧
      ∀ T : Set E, Even T.ncard → (T.Pairwise fun v w ↦ ¬ r v w) →
        ∃ (z : T → V) (N : G.Subgraph) (B : SimpleGraph V) (L : Set (SwitchPath G)),
          (∀ i : T, z i ∈ P.plan.options (pos i)) ∧
          Function.Injective (fun b : T × Bool ↦ if b.2 then z b.1 else (pos b.1).val) ∧
          N.IsMatching ∧ N.verts = Q ∪ Set.range z ∧ (∀ i, ∃ y ∈ Q, N.Adj (z i) y) ∧
          Activated G P.plan.strands (names (fun i : T ↦ (pos i).val) z) B ∧
          Result B L P.plan.U (tips P.plan.strands P.plan.U)
            (names (fun i : T ↦ (pos i).val) z) := by
  obtain ⟨r,hr,hsym,hdeg,run⟩ := hc
  refine ⟨r,hr,hsym,fun v ↦ (Nat.cast_le.mpr (hdeg v)).trans (Nat.floor_le (by positivity)),?_⟩
  exact fun T he hp ↦ P.plan.matched pos (run T he hp)

end Chvatal.V49.Collector

end

/- Chvatal.V49.Collector.Build -/
section

/-!
# Choosing a fixed set before the contacts are known

The access construction gives a family of tests. Partition the marks
and build the tree on labels using this family. The simultaneous sample
then pays the costs, preserves all cuts and supplies two representatives
for each possible end. Neither the sample nor the resulting set of roots
depends on the subset of contacts to be used.
-/

namespace Chvatal.V49.Collector

open Quant Marks SimpleGraph Finset
open Chvatal.Cells (Positions PrivateTrees)
open scoped Classical

variable {V X S E : Type*} [Fintype V] [Nonempty V] [Fintype X] [Finite S] [Finite E]
    {F J : SimpleGraph V} {R P Z U : Set V} {s m a : ℕ} {c : ℝ}

theorem collect (D : Data F J R P Z s c) (hs : t^60000 ≤ s) (hm : s^400 ≤ m)
    (hc : 0 < c) (hu : c ≤ 10^160)
    (A : Positions U X S a (4*Roots.rounds s+2) (Roots.width m+1))
    (ho : ∀ x, (s:ℝ)^(1.53:ℝ) ≤ ((A.possible x).ncard:ℝ))
    (hn : ∀ v, ((A.near v).ncard:ℝ) ≤ (s:ℝ)^(3.74:ℝ))
    (hout : ∀ i, Disjoint (A.strands i) (R ∪ Z))
    (pos : E → X) (hpos : ∀ u, ({v | pos v = u}.ncard:ℝ) ≤ (t:ℝ)^(1.085:ℝ)) :
    ∃ Q : Set V, Even Q.ncard ∧ Q ⊆ R ∪ Z ∧ PrivateTrees J Q P ((s:ℝ)^(0.0001:ℝ)) ∧
      A.Compatible J Q pos ⌊(m:ℝ)^(0.012:ℝ)⌋₊ := by
  have hs₁ : 6 ≤ s :=
    (show 6 ≤ t by decide).trans (Roots.base_le hs)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast Private.one_le hs
  have hmk := (D.marks (Classical.arbitrary V)).1
  have hp := lt_of_lt_of_le (by norm_num [βR,k,f] : 0 < βR * f) hmk
  obtain ⟨x,hx,_⟩ := Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hp).ne'
  let _ : Nonempty R := ⟨⟨x,hx⟩⟩
  obtain ⟨B,hgeo,hb,hf,hpriv⟩ := D.geometry hs
  obtain ⟨L,hL⟩ := Marks.links (by omega : 2 ≤ s) D.disjoint
    (fun z _ ↦ D.marks z) (fun x _ ↦ D.connectors x) (D.sparse F D.sub D.degree)
  obtain ⟨M⟩ := cells L hL D.disjoint hs₁ (scale_large hs) B
    (fun i ↦ (hb i).trans (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))) hf
  obtain ⟨S,hlen,hfreq,hpair⟩ := lists A M.label hs (fun r _ ↦ D.degree r)
    (fun u _ ↦ (D.marks u).1) (fun i ↦ (M.fiber i).le.trans (M.size _ i.property).2)
    ho hn
  obtain ⟨hp,hp'⟩ := Sample.probability_bounds hs'
  obtain ⟨W,hw,finish⟩ := M.layer_finish (J.induce R) hs hgeo D.power hc hu
    (D.sparse_on R) D.expansion D.sub le_rfl hp hp' (Sample.cut_margin hs)
  obtain ⟨T,hcut,hit,hcost⟩ := M.draw hs hb hf hw S hlen hfreq
  obtain ⟨H,hH,C,he,hsub,hpay,hkeep⟩ := finish T hcut hcost
  obtain ⟨z,r,hz,hi,hr,hk⟩ := hpair T hit
  refine ⟨C.Q,he,hsub,hpriv _ hsub hpay,matching (C := C) A hs hm hH M.even_labels hn
    (fun i ↦ (hout i).mono_right hsub) z (fun x b ↦ M.label (r x b)) hz hi ?_ hk pos hpos⟩
  exact fun x b ↦ ⟨_,hkeep _ (hr x b).1,D.sub (hr x b).2⟩

end Chvatal.V49.Collector

end
