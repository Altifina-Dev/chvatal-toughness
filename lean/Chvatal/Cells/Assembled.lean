import Chvatal.Cells.Budget
import Chvatal.Cells.Radii
import Chvatal.Cells.Layer
import Chvatal.Cuts.Fibres

/-!
# The label tree of Section 8.5

The labels are the cells of the chosen partition. Every projected edge
remembers a pair of adjacent marks. The tree spans all labels, has degree
at most 201B and satisfies all the charge bounds at once.
-/

noncomputable section

namespace Chvatal.Cells.Links

open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {d s g : ℕ}
    {L : Links F R Z d} {W : I → Finset V}

def Forest {U K : Type*} {G : SimpleGraph U} {l : U → K}
    (T : Finset (Projected G l)) : Prop :=
  (projection G l).IsForest T

namespace Division

variable (A : L.Division s W)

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

theorem fiber_bounds (hd : 1 < d) (k : A.Label) :
    minSize d s ≤ ({v | A.label v = k}.ncard : ℝ) ∧
      ({v | A.label v = k}.ncard : ℝ) ≤ ratio d * minSize d s := by
  have hD : 0 < (D₀ d : ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (by decide : 0 < 10 ^ 16) (by omega : 0 < d))
  obtain ⟨hl, hu⟩ := A.size _ k.property
  rw [A.fiber, minSize, div_le_iff₀' (by positivity)]
  refine ⟨by exact_mod_cast hl, (Nat.cast_le.mpr hu).trans_eq ?_⟩
  unfold ratio
  push_cast
  field_simp
  ring

theorem sizes (hd : 1 < d) (hs : 1 ≤ s) :
    Cuts.Sizes A.label ⌈minSize d s⌉₊ (ratio d) := by
  have hD : 0 < D₀ d := Nat.mul_pos (by decide : 0 < 10 ^ 16) (by omega : 0 < d)
  have hmin : 0 < minSize d s := by
    have hh : 0 < s := hs
    unfold minSize
    positivity
  refine ⟨Nat.ceil_pos.mpr hmin, by unfold ratio; positivity, fun k => ?_, fun k => ?_⟩
  · exact Nat.ceil_le.mpr (A.fiber_bounds hd k).1
  · have hh := (A.fiber_bounds hd k).2.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
    exact_mod_cast hh

def SpanningLayer (G : SimpleGraph R) (T : Finset (Projected G A.label)) : Prop :=
  Forest T ∧
  (∀ i j, (projection G A.label).Linked T i j) ∧
  (∀ k, (Projected.incident T k).card ≤ 201 * ratio d) ∧
    ∀ i, ∑ e ∈ T, ∑ x ∈ e.ends, A.cost i x ≤ (s : ℝ) ^ (19.8 : ℝ)

end Division

/-- The order threshold only depends on the fixed d, g and c. -/
theorem spanning_layer {c : ℝ} (hd : 1 < d) (hg : 1 < g) (hc : 0 < c) :
    ∃ n : ℕ, ∀ s : ℕ, n ≤ s →
      ∀ {V : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} [Nonempty R]
        (M : Access V) (L : Links F R Z d) (A : L.Division s (fun x => M.ball x (full g s)))
        (G : SimpleGraph R) (f q : ℕ),
      Disjoint R Z → 0 < f → 4 * f ≤ q →
      (∀ x, ((M.step x).card : ℝ) ≤ (g : ℝ) ^ (1.000001 : ℝ)) →
      Power G (1 / 4) c →
      (∀ I : Set R, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard) →
      (∀ X : Set R, X.ncard ≤ s ^ 100 → ∀ H : SimpleGraph X, H ≤ G.induce X →
        (∀ x, (H.neighborSet x).ncard ≤ f) → 4 * H.edgeSet.ncard ≤ f * X.ncard) →
      ∃ T : Finset (Projected G A.label), A.SpanningLayer G T := by
  obtain ⟨n, hn⟩ := layer_scale hd hc
  obtain ⟨m, hm⟩ := exists_nat_ge ((g : ℝ) ^ (1000 : ℝ))
  refine ⟨max n m, ?_⟩
  intro s hs V _ F R Z _ M L A G f q hdis hf hq hdeg hp hex hsparse
  obtain ⟨hs₀, hg'⟩ := max_le_iff.mp hs
  obtain ⟨hs₁, hb, hbc, hcharge, hsmall, hcov⟩ := hn s hs₀
  obtain ⟨hsf, _, hD, hZ⟩ := M.radii hg hs₁ (ell_large hg hs₁ (hm.trans (Nat.cast_le.mpr hg')))
    hdeg
  let _ : Nonempty A.Label := ⟨A.label (Classical.arbitrary R)⟩
  let balls (r : ℕ) (x : V) := M.ball x r
  let r := small g s
  let r' := full g s - r
  have hdbl (i : V) (u) (hu : u ∈ balls r i) (v) (hv : v ∈ balls r i) :
      v ∈ balls (r + r) u := M.triangle (M.symmetric hu) hv
  have hcover (i : V) : balls (full g s) i ⊆ (balls r' i).biUnion (balls r) := by
    change M.ball i (full g s) ⊆ (M.ball i r').biUnion (fun y => M.ball y r)
    rw [← M.add, show r' + r = full g s from Nat.sub_add_cancel hsf]
  obtain ⟨T, hf', hl, hi, hcost⟩ := layer hp hf hq hsparse hex hc hb hbc
    (fun k => (A.fiber_bounds hd k).1) (fun k => (A.fiber_bounds hd k).2)
    A.charge (balls r) (balls (r + r)) (balls (full g s)) (balls r')
    (by positivity) (by positivity) (by positivity)
    hdbl hD (fun x => (A.charge_log x).trans hcharge) (A.charge_bound hdis)
    hsmall hcover (fun i => (mul_le_mul_of_nonneg_right (hZ i) (by positivity)).trans hcov)
  refine ⟨T, hf', hl, hi, fun i => ?_⟩
  simpa only [Projected.bill, Projected.contribution, Division.cost, balls] using hcost i

end Chvatal.Cells.Links
