import Chvatal.Strands.Balls
import Chvatal.Strands.Allocate

/-!
# Obtaining the extension slots and the trees

The initial tests count the old ends of the short cover, including every
singleton. The private-neighbor theorem supplies slots towards W for
all vertices near these ends.
-/

namespace Chvatal.Strands.Routing

open SimpleGraph LocalHall
open scoped Classical

variable {V : Type*} [Fintype V] {F G H : SimpleGraph V} {A W : Set V}
    {t M u w l q : ℕ} (R : Routing F A W t M)

lemma parents (ht : PivotScale t) (hu : 2 ≤ u) (hell : 1000 ≤ Cells.ell t u)
    (hM : u ≤ M) (hq : (q : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ))
    (h : ShortCover G A (R.tests u) l q H) :
    Nonempty (Private R.graph (R.metric.near (tips H A) (2 * rotationDepth t u))
      W (3 * pivotCount t)) := by
  let D := R.metric.near (tips H A) (2 * rotationDepth t u)
  have hc (x) : (((tips H A ∩ ↑(R.metric.ball x
      (pivotRadius t u + 2 * rotationDepth t u))).ncard : ℕ) : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ) := by
    refine le_trans (Nat.cast_le.mpr ?_) hq
    refine le_trans (Set.ncard_le_ncard ?_) (h.few _ (show R.test u x ∈ R.tests u from ⟨x, rfl⟩))
    exact fun _ hx ↦ ⟨⟨hx.1.1, hx.2⟩, hx.1⟩
  obtain ⟨a, ha⟩ := pivots Prod.fst (R.towards true) R.metric (tips H A) D id
    ht hu hell hM (fun x ↦ (R.small x).trans (by linarith))
    (fun e ↦ R.step (R.edge (e.1, true, e.2))) (R.density true)
    (fun y _ ↦ Nat.cast_le.mpr (list_size y t)) Set.Subset.rfl hc
  refine ⟨a, ?_, ?_⟩
  · intro i
    obtain ⟨e, _, he⟩ := (ha i).2
    rw [← he]
    exact R.target (e.1, true, e.2)
  · intro i
    obtain ⟨e, hu, he⟩ := (ha i).2
    rw [← he, ← hu]
    exact R.edge (e.1, true, e.2)

lemma allocate (ht : PivotScale t) (hu : 2 ≤ u) (hell : 1000 ≤ Cells.ell t u)
    (hM : u ≤ M) (hq : (q : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ))
    (hw : w+1 ≤ 2 * rotationDepth t u) (sub : F ≤ G) (apart : Disjoint A W)
    (h : ShortCover G A (R.tests u) l q H) :
    Nonempty (Allocation G H R.graph A W
      (R.metric.near (tips H A) (2 * rotationDepth t u)) (pivotCount t) w) := by
  obtain ⟨P⟩ := R.parents ht hu hell hM hq h
  have hp : 0 < pivotCount t := by
    have := ht.large
    unfold pivotCount
    exact Nat.ceil_pos.mpr (by positivity)
  refine ⟨P.restrict (by omega), apart, R.sub.trans sub, ?_⟩
  intro r hr z hz
  have hm := in_ball R.metric (K := R.graph) (fun _ _ ↦ R.step) r (w+1) hz
  exact ⟨r, hr, R.metric.ball_mono r hw hm⟩

include R in
lemma contacts (ht : 0 < t) :
    ∃ c : V → V, (∀ v, c v ∈ A ∧ F.Adj v (c v)) ∧
      ∀ x, ({v | c v = x}.ncard : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) := by
  let j (v : V) : Thinning.Trial V Bool t := (v, false, ⟨0, ht⟩)
  refine ⟨fun v ↦ R.head (j v), fun v ↦ ⟨R.target (j v), R.factor (j v)⟩, ?_⟩
  intro x
  have hi : Function.Injective j := fun _ _ he ↦ (Prod.mk.inj he).1
  let U := Finset.univ.filter fun i ↦ i.1 = x ∨ R.head i = x
  have le : {v | R.head (j v) = x}.ncard ≤ (↑U : Set (Thinning.Trial V Bool t)).ncard :=
    Set.ncard_le_ncard_of_injOn j
      (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hv⟩) hi.injOn
  rw [Set.ncard_coe_finset] at le
  exact (Nat.cast_le.mpr le).trans ((R.degree x).trans (sub_le_self _ (by norm_num)))

end Chvatal.Strands.Routing
