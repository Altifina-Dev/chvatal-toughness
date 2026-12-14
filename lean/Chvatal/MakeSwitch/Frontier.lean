import Chvatal.MakeSwitch.Access

/-!
# Many short paths with distinct last vertices

A lower bound on cycle length makes a sufficiently short simple path unique
between its ends. Grow paths from a fixed root in a chosen vertex set. Each
last vertex has at most one neighbor already on its path, and the extensions
from different last vertices are distinct.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {Z : Set V} {a x y : V} {g b r : ℕ}

def NoShortCycle (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ ⦃v⦄ (p : G.Walk v v), p.IsCycle → g ≤ p.length

theorem NoShortCycle.mono (hg : NoShortCycle G g) (h : H ≤ G) : NoShortCycle H g := by
  intro v p hp
  simpa using hg (p.mapLe h) (hp.mapLe h)

lemma NoShortCycle.unique (hg : NoShortCycle G g) {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hl : p.length + q.length < g) : p = q := by
  by_contra hn
  obtain ⟨_, _, _, c, hc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hn
  exact hl.not_ge ((hg c hc).trans hlen)

lemma NoShortCycle.old_neighbor (hg : NoShortCycle G g) {p : G.Walk a x}
    (hp : p.IsPath) (hl : p.length + 1 < g) (e : G.Adj x y) (hy : y ∈ p.support) :
    y = p.penultimate := by
  classical
  have hr : y ∈ p.reverse.support := by simpa
  have hlen : (p.reverse.takeUntil y hr).length + e.toWalk.length < g := by
    have := p.reverse.length_takeUntil_le_length hr
    rw [Walk.length_reverse] at this
    change _ + 1 < g
    omega
  have he := hg.unique (hp.reverse.takeUntil hr) e.isPath_toWalk hlen
  have h := congrArg Walk.snd he
  rw [Walk.snd_takeUntil e.ne.symm, Walk.snd_reverse] at h
  exact h.symm

def frontier (G : SimpleGraph V) (Z : Set V) (a : V) (r : ℕ) : Set V :=
  {x | ∃ p : G.Walk a x, p.IsPath ∧ p.length = r ∧ ∀ z ∈ p.support, z ∈ Z}

lemma frontier_subset : frontier G Z a r ⊆ Z := by
  rintro x ⟨p, _, _, h⟩
  exact h _ p.end_mem_support

/-- At least d neighbors within the indicated vertex set at every vertex of
the set. We use the ambient vertex type throughout. -/
def MinNeighbors (G : SimpleGraph V) (Z : Set V) (d : ℕ) : Prop :=
  ∀ x ∈ Z, d ≤ (G.neighborSet x ∩ Z).ncard

lemma MinNeighbors.mono {d : ℕ} (h : MinNeighbors G Z d) (hb : b ≤ d) :
    MinNeighbors G Z b := fun x hx ↦ hb.trans (h x hx)

private lemma penultimate_copy {z} (p : G.Walk a x) (h : x = z) :
    (p.copy rfl h).penultimate = p.penultimate := by subst z; rfl

variable [Finite V]

/-- Every distinct path endpoint has b distinct successors at the next
level, and no new endpoint belongs to two different parents. -/
theorem frontier_step (hg : NoShortCycle G g) (hd : MinNeighbors G Z (b + 1))
    (a : V) (hr : 2 * (r + 1) < g) :
    (frontier G Z a r).ncard * b ≤ (frontier G Z a (r + 1)).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let X := frontier G Z a r
  let Y := frontier G Z a (r + 1)
  have paths (x : X) : ∃ p : G.Walk a x.val, p.IsPath ∧ p.length = r ∧ ∀ z ∈ p.support, z ∈ Z :=
    x.property
  choose p hp hl hz using paths
  let children (x : X) := (G.neighborSet x.val ∩ Z) \ {(p x).penultimate}
  have large (x : X) : b ≤ (children x).ncard := by
    have h := hd x.val (frontier_subset x.property)
    have h' := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet x.val ∩ Z) {(p x).penultimate}
    rw [Set.ncard_singleton] at h'
    unfold children
    omega
  have enough (x : X) : Nonempty (Fin b ↪ children x) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact large x
  let c (x : X) := (enough x).some
  let node (w : X × Fin b) := (c w.1 w.2).val
  have adj (w : X × Fin b) : G.Adj w.1.val (node w) := (c w.1 w.2).property.1.1
  let q (w : X × Fin b) := (p w.1).concat (adj w)
  have simple (w) : (q w).IsPath := by
    refine (hp _).concat ?_ _
    intro he
    have hlen : (p w.1).length + 1 < g := by rw [hl]; omega
    exact (c w.1 w.2).property.2 (hg.old_neighbor (hp _) hlen (adj w) he)
  have len (w) : (q w).length = r + 1 := by simp [q, hl]
  have self (w) : node w ∈ Y := by
    refine ⟨q w, simple w, len w, fun z h ↦ ?_⟩
    unfold q at h
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    exact h.elim (hz w.1 z) (fun he ↦ he.symm ▸ (c w.1 w.2).property.1.2)
  let f (w : X × Fin b) : Y := ⟨node w, self w⟩
  have inj : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have he' : node (x, i) = node (y, j) := congrArg Subtype.val he
    have eq := hg.unique (simple (x, i))
      (show ((q (y, j)).copy rfl he'.symm).IsPath by rw [Walk.isPath_copy]; exact simple _)
      (by rw [Walk.length_copy, len, len]; omega)
    have hp' := congrArg Walk.penultimate eq
    rw [penultimate_copy] at hp'
    simp [q] at hp'
    have hxy : x = y := Subtype.ext hp'
    subst y
    have hij := (c x).injective (show c x i = c x j from Subtype.ext he')
    rw [hij]
  have h := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_prod, Fintype.card_fin, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at h

theorem frontier_bound (hg : NoShortCycle G g) (hd : MinNeighbors G Z (b + 1))
    (ha : a ∈ Z) (hr : 2 * r < g) : b ^ r ≤ (frontier G Z a r).ncard := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, Walk.nil, Walk.IsPath.nil, rfl, by simpa⟩
  | succ r ih =>
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (frontier_step hg hd a hr)

/-- A finite minimum-degree graph has a short cycle as soon as the path
growth bound would exceed the available vertices. -/
theorem exists_short_cycle (hd : MinNeighbors G Z (b + 1)) (ha : a ∈ Z)
    (hr : Z.ncard < b ^ r) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length ≤ 2 * r := by
  by_contra! h
  have hg : NoShortCycle G (2 * r + 1) := fun {_} C hc ↦ h _ C hc
  exact hr.not_ge ((frontier_bound hg hd ha (Nat.lt_succ_self _)).trans
    (Set.ncard_le_ncard frontier_subset))

end Chvatal.MakeSwitch
