import Chvatal.MakeSwitch.Frontier
import Chvatal.MakeSwitch.Geodesic

/-!
# Branches at the paired vertices of a shortest cycle

Delete the cycle edges and the vertices of the shortest access. The roots
are cycle vertices other than the access terminal. A short walk between
two distinct cycle vertices in the remaining graph would give a shorter
cycle. This separates the branches and excludes every other cycle vertex
from each branch.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {x y a v : V} {Z : Set V}
  {b m h : ℕ} {C : H.Walk a a} {A : G.Walk v a}

/-- Between two vertices on a closed walk, one of the two arcs has length
at most half the length of the walk. -/
lemma short_arc (hx : x ∈ C.support) (hy : y ∈ C.support) :
    ∃ p : C.toSubgraph.spanningCoe.Walk x y, 2 * p.length ≤ C.length := by
  classical
  let D := C.transfer C.toSubgraph.spanningCoe (fun e he ↦ by
    rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph]
    exact he)
  have hD : x ∈ D.support := by simpa [D]
  let R := D.rotate x hD
  have hm : y ∈ R.support := by simpa [R, D]
  have hl : (R.takeUntil y hm).length + (R.dropUntil y hm).length = C.length := by
    rw [← Walk.length_append, R.take_spec hm]
    simp [R, D]
  by_cases hs : 2 * (R.takeUntil y hm).length ≤ C.length
  · exact ⟨_, hs⟩
  · exact ⟨(R.dropUntil y hm).reverse, by rw [Walk.length_reverse]; omega⟩

lemma no_shortcut (hg : NoShortCycle H C.length) (hx : x ∈ C.support) (hy : y ∈ C.support)
    (p : (H \ C.toSubgraph.spanningCoe).Walk x y) (hl : 2 * p.length < C.length) :
    x = y := by
  classical
  by_contra hn
  obtain ⟨q, hq⟩ := short_arc hx hy
  have hp := p.length_bypass_le_length
  have hq' := q.length_bypass_le_length
  have he := hg.unique (p.bypass_isPath.mapLe (show H \ C.toSubgraph.spanningCoe ≤ H from sdiff_le))
    (q.bypass_isPath.mapLe C.toSubgraph.spanningCoe_le)
    (by rw [Walk.length_mapLe, Walk.length_mapLe]; omega)
  have hs : p.bypass.snd = q.bypass.snd := by
    simpa [Walk.snd] using congrArg Walk.snd he
  have hp' := p.bypass.adj_snd (Walk.not_nil_of_ne hn)
  rw [sdiff_adj, hs] at hp'
  exact hp'.2 (q.bypass.adj_snd (Walk.not_nil_of_ne hn))

/-- The selected vertices stay in Z and outside the entire access. -/
def active (Z : Set V) (A : G.Walk v a) : Set V := {z | z ∈ Z ∧ z ∉ A.support}

variable [Finite V]

lemma residual_degree (hsub : H ≤ G) (hc : C.IsCycle) (hg : A.length = G.dist v a)
    (hd : MinNeighbors H Z (b + 6)) :
    MinNeighbors (H \ C.toSubgraph.spanningCoe) (active Z A) (b + 1) := by
  intro z hz
  let U := (H \ C.toSubgraph.spanningCoe).neighborSet z ∩ active Z A
  let D := C.toSubgraph.spanningCoe.neighborSet z
  let B := {x | x ∈ A.support ∧ G.Adj z x}
  have hd' : D.ncard ≤ 2 := by
    by_cases hn : D.Nonempty
    · exact (hc.isCycles_spanningCoe_toSubgraph hn).le
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
      omega
  have hs : H.neighborSet z ∩ Z ⊆ U ∪ D ∪ B := by
    rintro x ⟨e, hx⟩
    by_cases hb : x ∈ A.support
    · exact .inr ⟨hb, hsub e⟩
    by_cases he : x ∈ D
    · exact .inl (.inr he)
    exact .inl (.inl ⟨⟨e, he⟩, hx, hb⟩)
  have h₁ := (hd _ hz.1).trans ((Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _))
  have h₂ := Set.ncard_union_le U D
  have h₃ : B.ncard ≤ 3 := lost_neighbors hg z
  change b + 1 ≤ U.ncard
  omega

/-- All the short paths needed from the paired vertices to the leaf sets,
including a uniform lower bound on each number of leaves. -/
theorem branches_of_shortest (hsub : H ≤ G) (R : Rim C m) (hg : NoShortCycle H C.length)
    (hZ : ∀ x ∈ C.support, x ∈ Z) (hd : MinNeighbors H Z (b + 6))
    (hA : A.length = G.dist v a) (hm : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (hh : 1 ≤ h) (hshort : 4 * h < C.length) :
    ∃ T : Branches (C.mapLe hsub) A m h, ∀ i t,
      T.leaves i t ⊆ Z \ forbidden (C.mapLe hsub) A ∧ b ^ h ≤ (T.leaves i t).ncard := by
  classical
  let K := H \ C.toSubgraph.spanningCoe
  have hk : K ≤ H := sdiff_le
  have hkg : K ≤ G := hk.trans hsub
  have hmin : MinNeighbors K (active Z A) (b + 1) := residual_degree hsub R.cycle hA hd
  have hR : Rim (C.mapLe hsub) m := ⟨R.cycle.mapLe hsub, by rw [Walk.length_mapLe, R.length]⟩
  let root (i : Fin m) (t : Bool) := point (C.mapLe hsub) i.val t
  have hC (i : Fin m) (t) : root i t ∈ C.support := by
    rw [← C.support_mapLe_eq_support hsub]
    exact hR.point_mem i.isLt.le t
  have hr (i : Fin m) (t) : root i t ∈ active Z A :=
    ⟨hZ _ (hC i t), fun he ↦ hR.point_ne_start i.isLt.le t (hm _ he (hC i t))⟩
  let L (i) (t) := frontier K (active Z A) (root i t) h
  have paths (i t) (x : L i t) : ∃ p : K.Walk (root i t) x.val,
      p.IsPath ∧ p.length = h ∧ ∀ z ∈ p.support, z ∈ active Z A := x.property
  choose p hp hl hz using paths
  have off (i t x z) (hu : z ∈ (p i t x).support) (hc : z ∈ C.support) : z = root i t := by
    have hu' := (p i t x).length_takeUntil_le_length hu
    rw [hl] at hu'
    exact (no_shortcut hg (hC i t) hc ((p i t x).takeUntil z hu) (by omega)).symm
  have sep (i j) (hij : i ≠ j) (t u x y z) (h₁ : z ∈ (p i t x).support)
      (h₂ : z ∈ (p j u y).support) : False := by
    have hl₁ := (p i t x).length_takeUntil_le_length h₁
    have hl₂ := (p j u y).length_takeUntil_le_length h₂
    rw [hl] at hl₁ hl₂
    have eq := no_shortcut hg (hC i t) (hC j u)
      (((p i t x).takeUntil z h₁).append ((p j u y).takeUntil z h₂).reverse)
      (by rw [Walk.length_append, Walk.length_reverse]; omega)
    exact hij (Fin.ext (hR.point_inj i.isLt.le j.isLt.le eq).1)
  refine ⟨{
    leaves := L
    branch := fun i t x ↦ (p i t x).mapLe hkg
    length := fun i t x ↦ by rw [Walk.length_mapLe, hl]
    off := ?_
    avoid := ?_
    apart := ?_
  }, ?_⟩
  · intro i t x z hu hc
    rw [Walk.support_mapLe_eq_support] at hu hc
    exact off i t x z hu hc
  · intro i t x z hu
    rw [Walk.support_mapLe_eq_support] at hu
    exact (hz i t x z hu).2
  · intro i j hij t u x y z hu hw
    rw [Walk.support_mapLe_eq_support] at hu hw
    exact sep i j hij t u x y z hu hw
  · intro i t
    refine ⟨?_, frontier_bound (hg.mono hk) hmin (hr i t) (by omega)⟩
    intro x hx
    have hact : x ∈ active Z A := frontier_subset hx
    refine ⟨hact.1, ?_⟩
    rintro (ha | hc)
    · exact hact.2 ha
    rw [Walk.support_mapLe_eq_support] at hc
    let y : L i t := ⟨x, hx⟩
    have he := off i t y _ (p i t y).end_mem_support hc
    have hn := (hp i t y).nil_iff_eq.mpr he.symm
    have := (Walk.length_eq_zero_iff.mpr hn)
    rw [hl] at this
    omega

end Chvatal.MakeSwitch
