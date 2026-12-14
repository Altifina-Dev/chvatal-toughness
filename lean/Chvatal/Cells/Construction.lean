import Chvatal.Cells.Voronoi
import Chvatal.Cells.Tree

/-!
# Even partitions into rooted cells

Each cell carries its actual tree on marks, with the original connector
remembered for each edge. The rooted pieces use the same parent steps
as the original center forest, and hence preserve descendant bounds.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {d s : ℕ}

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

namespace Links

variable (L : Links G R Z d) {B : I → Finset V}

/-- The sizes are recorded without rounding. The first inequality is
equivalent to s/(3D₀) ≤ |X| and the second upper bound equals
30D₀² times this lower bound. -/
structure Division (s : ℕ) (B : I → Finset V) where
  centers : L.Centers s B
  cells : Finpartition (univ : Finset R)
  even : Even cells.parts.card
  size : ∀ X ∈ cells.parts, s ≤ 3 * D₀ d * X.card ∧ X.card ≤ 10 * D₀ d * s
  rooted : ∀ X ∈ cells.parts, ∃ r, centers.forest.Rooted X r

theorem Centers.divide {L : Links G R Z d} (C : L.Centers s B)
    (hd : 1 ≤ D₀ d) (hs : 6 ≤ s) (hdeg : ∀ v, (L.incident v).card ≤ D₀ d) :
    Nonempty (L.Division s B) := by
  obtain ⟨k, hk, hl, hks, hm⟩ := split_sizes hd hs
  obtain ⟨P, he, hp⟩ := C.forest.even_partition (C.child_count hdeg) hk hks hm
    C.classes C.large_classes
  exact ⟨C, P, he, (fun X hX => ⟨hl.trans (Nat.mul_le_mul_left _ (hp X hX).1),
    (hp X hX).2.1⟩), fun X hX => (hp X hX).2.2⟩

namespace Division

variable {L} (A : L.Division s B)

def tree (X : Finset R) := A.centers.forest.graph X

theorem isTree {X : Finset R} (h : X ∈ A.cells.parts) : (A.tree X).IsTree := by
  obtain ⟨r, hr⟩ := A.rooted _ h
  exact A.centers.forest.isTree hr

def root {X : Finset R} (h : X ∈ A.cells.parts) : X :=
  ⟨(A.rooted _ h).choose, (A.rooted _ h).choose_spec.1⟩

theorem distance {X : Finset R} (h : X ∈ A.cells.parts) (x : X) :
    (((A.tree X).dist x (A.root h)) : ℝ) ≤ 1.002 * scale d s :=
  (Nat.cast_le.mpr ((A.centers.forest.distance (A.rooted _ h).choose_spec x).trans
    (A.centers.level_le_cover _))).trans A.centers.depth

def shallow : Finset R := L.shallow (shallowRadius d s) A.centers.chosen

theorem weight (i : I) :
    ∑ y ∈ A.shallow, L.markWeight (B i) y ≤ (s : ℝ) ^ (19.97 : ℝ) :=
  A.centers.shallow_bound i

def descendants (X : Finset R) (x : R) : Finset R := A.centers.forest.below X x

theorem descendant_bound (X : Finset R) (x : R) (hx : x ∉ A.shallow) :
    ((A.descendants X x).card : ℝ) ≤ (s : ℝ) ^ (0.055 : ℝ) :=
  A.centers.below_bound X x hx

theorem realizes {X : Finset R} {x y : X} (h : (A.tree X).Adj x y) :
    ∃ j : Index R d, s(j.1, L.head j) = s(x.val, y.val) := by
  have hh : y.val ∈ L.star x.val := by
    rcases h.2 with he | he
    · exact he ▸ A.centers.parent_mem x.val
    · exact L.star_symm (he ▸ A.centers.parent_mem y.val)
  rcases L.mem_star.mp hh with he | ⟨j, hj⟩
  · exact (h.1 (Subtype.ext he.symm)).elim
  · exact ⟨j, Sym2.eq_iff.mpr (hj.imp_right And.symm)⟩

end Division

/-- The cell lemma of Section 8.4, uniformly for all sufficiently large s.
The input link bounds come from Section 8.3, and the two ball conditions
follow from bounded size and symmetry of the ambient metric balls. -/
theorem cells (hd : 1 < d) (hD : (D₀ d : ℝ) + 1 ≤ (d : ℝ) ^ (1.00001 : ℝ)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V I : Type*} [Fintype V] [Fintype I]
      {G : SimpleGraph V} {R Z : Set V} (L : Links G R Z d) (B : I → Finset V),
    Disjoint R Z →
    (∀ v, (L.incident v).card ≤ D₀ d) →
    (∀ X : Finset R, X.card ≤ s ^ 10 →
      ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card) →
    (∀ i, ((B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) →
    (∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) →
    Nonempty (L.Division s B) := by
  obtain ⟨n, hn⟩ := centers_scale hd
  refine ⟨max 6 n, ?_⟩
  intro s hs V I _ _ G R Z L B hdis hdeg hsmall hb hb'
  obtain ⟨hs₁, hs₂⟩ := max_le_iff.mp hs
  obtain ⟨hs', h, hd', ht⟩ := hn s hs₂
  obtain ⟨C⟩ := L.centers hd hD hdis hs' h hd' ht hdeg hsmall B hb hb'
  exact C.divide (Nat.mul_pos (by decide : 0 < 10 ^ 16) (show 0 < d by omega)) hs₁ hdeg

end Links

end Chvatal.Cells
