import Chvatal.MakeSwitch.Access
import Chvatal.MakeSwitch.Selection

/-!
# From short paths of small weight to an accessed switch

For each paired vertex on the cycle, supply paths from that vertex to a
set of leaves. The paths used for different pairs lie in disjoint regions.
The weighted assertion concerns only the part between two leaves. The
extensions back to the cycle are allowed to depend on both leaf choices.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a v : V}
  {m h L : ℕ} {C : G.Walk a a} {A : G.Walk v a}

/-- Paths to leaves. Only the displayed consequences of the trees in
Section 9.1 are needed. Paths belonging to one pair may intersect. -/
structure Branches (C : G.Walk a a) (A : G.Walk v a) (m h : ℕ) where
  leaves : Fin m → Bool → Set V
  branch : ∀ i t (x : leaves i t), G.Walk (point C i.val t) x.val
  length : ∀ i t x, (branch i t x).length ≤ h
  off : ∀ i t x z, z ∈ (branch i t x).support → z ∈ C.support → z = point C i.val t
  avoid : ∀ i t x z, z ∈ (branch i t x).support → z ∉ A.support
  apart : ∀ i j, i ≠ j → ∀ t u x y z,
    z ∈ (branch i t x).support → z ∉ (branch j u y).support

variable [Fintype V] {η δ : ℝ}

/-- The weighted path assertion for a pair of leaf sets. The homogeneous
inequality includes zero weights and does not require normalization. -/
def LightPaths (G : SimpleGraph V) (X Y F : Set V) (L : ℕ) (η : ℝ) : Prop :=
  ∀ w : V → ℝ, 0 ≤ w → ∃ x : X, ∃ y : Y, ∃ P : G.Walk x.val y.val,
    P.length ≤ L ∧ (∀ z ∈ P.support, z ∉ F) ∧
    dot w (mark {z | z ∈ P.support}) ^ 2 ≤ η * dot w w

/-- All the choices following the weighted bound of Section 9.1. The
resulting access has the original vertex list. -/
theorem of_light_paths (R : Rim C m) (hp : A.IsPath)
    (hC : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (T : Branches C A m h)
    (light : ∀ i, LightPaths G (T.leaves i false) (T.leaves i true)
      {z | z ∈ A.support ∨ z ∈ C.support} L η)
    (hη : 0 < η) (hδ : 0 ≤ δ) (hm : η * (2 * ((h : ℝ) + 1)) ≤ δ ^ 2)
    (hs : (m : ℝ) ^ 2 * (9 * η + 6 * δ) < 1) :
    ∃ S : AccessedSwitch G v, S.switch.a = a ∧ S.access.support = A.support ∧
      S.vertices.ncard ≤ A.length + 4 + m * (2 * h + L + 1) := by
  classical
  let D := {w : V → ℝ // 0 ≤ w}
  choose x y p hlen havoid hweight using fun i (w : D) ↦ light i w.val w.property
  let l (i) (w : D) := T.branch i false (x i w)
  let r (i) (w : D) := T.branch i true (y i w)
  let P (i) (w : D) := {z | z ∈ (p i w).support}
  let E (i) (w : D) := {z | z ∈ (l i w).support} ∪ {z | z ∈ (r i w).support}
  have short (i) (w : D) : ((E i w).ncard : ℝ) ≤ 2 * ((h : ℝ) + 1) := by
    have hl := (ncard_support_le (l i w)).trans (Nat.add_le_add_right (T.length i false _) 1)
    have hr := (ncard_support_le (r i w)).trans (Nat.add_le_add_right (T.length i true _) 1)
    have he : (E i w).ncard ≤ 2 * (h + 1) :=
      (Set.ncard_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add hl hr)
    exact_mod_cast he
  have sep (i j) (hij : i ≠ j) (w u : D) : Disjoint (E i w) (E j u) := by
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    rcases hz with hl | hr <;> rcases hz' with hl' | hr'
    · exact T.apart i j hij false false _ _ z hl hl'
    · exact T.apart i j hij false true _ _ z hl hr'
    · exact T.apart i j hij true false _ _ z hr hl'
    · exact T.apart i j hij true true _ _ z hr hr'
  obtain ⟨f, hf⟩ := disjoint_choices (D := fun _ ↦ D) P E hη (by positivity) hδ hm
    (by simpa using hs) (fun i w hw ↦ ⟨⟨w, hw⟩, hweight i ⟨w, hw⟩⟩) short sep
  let W (i) := ((l i (f i)).append (p i (f i))).append (r i (f i)).reverse
  have mem (i z) (hz : z ∈ (W i).support) : z ∈ P i (f i) ∪ E i (f i) := by
    simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with (hl | hp') | hr
    · exact .inr (.inl hl)
    · exact .inl hp'
    · exact .inr (.inr hr)
  refine of_joining_walks R hp hC W ?_ ?_ ?_ ?_
  · intro i j z hi hj
    by_contra hn
    exact Set.disjoint_left.mp (hf hn) (mem i z hi) (mem j z hj)
  · intro i z hz hc
    rcases mem i z hz with hu | hl | hr
    · exact (havoid i (f i) z hu (.inr hc)).elim
    · exact ⟨false, T.off i false _ z hl hc⟩
    · exact ⟨true, T.off i true _ z hr hc⟩
  · intro i z hz ha
    rcases mem i z hz with hu | hl | hr
    · exact havoid i (f i) z hu (.inl ha)
    · exact T.avoid i false _ z hl ha
    · exact T.avoid i true _ z hr ha
  · intro i
    simp only [W, l, r, Walk.length_append, Walk.length_reverse]
    have hl := T.length i false (x i (f i))
    have hr := T.length i true (y i (f i))
    have hh := hlen i (f i)
    omega

end Chvatal.MakeSwitch
