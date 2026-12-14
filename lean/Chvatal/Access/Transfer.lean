import Chvatal.Access.Regular

/-!
# Reading connectivity from the extracted paths

A path found by the degree-two decomposition uses all edges at each
of its vertices. Two distinct leaves connected by selected edges must
therefore be ends of the same extracted path. This also handles unused
isolated leaves and components without a leaf.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {X E : Set V} {Q : Set (SwitchPath G)}
    {x y : V} [Finite V]

structure Tracks (H : SimpleGraph V) (Q : Set (SwitchPath G)) (X : Set V) : Prop where
  inside : ∀ p ∈ Q, p.graph ≤ H
  degree : ∀ x, (H.neighborSet x).ncard ≤ 2
  leaf : ∀ x ∈ X, (H.neighborSet x).ncard ≤ 1
  ends : pairedEnds Q = {x | (H.neighborSet x).ncard % 2 = 1}
  sub : pairedEnds Q ⊆ X

namespace Tracks

variable (h : Tracks H Q X) {p : SwitchPath G}
include h

lemma saturated (hp : p ∈ Q) (hx : x ∈ p.vertices) (he : H.Adj x y) :
    y ∈ p.vertices := by
  have eq : p.graph.neighborSet x = H.neighborSet x := by
    refine Set.eq_of_subset_of_ncard_le (fun _ e ↦ h.inside _ hp e) ?_
    by_cases hm : x ∈ p.ends
    · rw [p.degree_end hm]
      exact h.leaf _ (h.sub ⟨_, hp, hm⟩)
    · rw [p.degree_internal hx hm]
      exact h.degree _
  have hm : y ∈ p.graph.neighborSet x := eq.symm ▸ (show y ∈ H.neighborSet x from he)
  exact p.vertex_of_adj (Adj.symm hm)

lemma stays (hp : p ∈ Q) (hx : x ∈ p.vertices) (hr : H.Reachable x y) :
    y ∈ p.vertices := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ e ih => exact h.saturated hp ih e

lemma same {c : V → Bool} (hc : Agrees Q c) (hx : x ∈ X) (hy : y ∈ X)
    (hr : H.Reachable x y) : c x = c y := by
  by_cases hn : x = y
  · rw [hn]
  obtain ⟨u, v, he, hu, _⟩ := LabelTrees.cross (B := {x}) hr rfl (Ne.symm hn)
  have he' : v ∈ H.neighborSet x := (show u = x from hu) ▸ he
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr (show (H.neighborSet x).Nonempty from ⟨v, he'⟩)
  have low := h.leaf _ hx
  have hm : x ∈ pairedEnds Q := by
    rw [h.ends, Set.mem_ofPred_eq]
    omega
  obtain ⟨p, hp, hx'⟩ := hm
  have hv := h.stays hp (p.ends_subset hx') hr
  refine hc p hp x hx' y ?_
  by_contra hy'
  have sub : p.graph.neighborSet y ⊆ H.neighborSet y := fun _ e ↦ h.inside _ hp e
  have le := (Set.ncard_le_ncard sub).trans (h.leaf _ hy)
  rw [p.degree_internal hv hy'] at le
  omega

lemma extend {c : V → Bool} (hc : Agrees Q c) :
    ∃ d : V → Bool, (∀ x ∈ X, d x = c x) ∧ ∀ x y, H.Adj x y → d x = d y := by
  classical
  let d (x : V) := decide (∃ z ∈ X, H.Reachable x z ∧ c z = true)
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [show d x = true ↔ _ from decide_eq_true_iff]
    exact ⟨by rintro ⟨z, hz, hr, he⟩; exact (h.same hc hx hz hr).trans he,
      fun he ↦ ⟨x, hx, Reachable.rfl, he⟩⟩
  · intro x y he
    apply Bool.eq_iff_iff.mpr
    simp only [d, decide_eq_true_iff]
    constructor
    · rintro ⟨z, hz, hr, hz'⟩
      exact ⟨z, hz, he.symm.reachable.trans hr, hz'⟩
    · rintro ⟨z, hz, hr, hz'⟩
      exact ⟨z, hz, he.reachable.trans hr, hz'⟩

end Tracks

lemma ExitTree.extract (T : ExitTree G X E) (sub : H ≤ T.graph)
    {Y : Set V} (hy : Y ⊆ X) (parity : ∀ z, z ∉ Y → Even (H.neighborSet z).ncard) :
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ pairedEnds Q ⊆ Y ∧ Tracks H Q X := by
  let D := {x | (H.neighborSet x).ncard % 2 = 1}
  have hs : D ⊆ Y := by
    intro x hx
    by_contra hn
    have := Nat.even_iff.mp (parity x hn)
    change (H.neighborSet x).ncard % 2 = 1 at hx
    omega
  have le (x) := Set.ncard_le_ncard
    (show H.neighborSet x ⊆ T.graph.neighborSet x from fun _ e ↦ sub e)
  have leaf (x) (hx : x ∈ X) := (le x).trans (T.leaves _ hx)
  have deg (x) : (H.neighborSet x).ncard ≤ 2 := by
    by_cases hx : x ∈ Y
    · exact (leaf _ (hy hx)).trans (by decide)
    have := Nat.even_iff.mp (parity _ hx)
    have := (le x).trans (T.degree x)
    omega
  obtain ⟨Q, hQ, hsub⟩ := decompose H (sub.trans T.sub) D (fun _ ↦ Iff.rfl) deg
  have bundle := T.bundle hQ (hs.trans hy) (fun p hp ↦ (hsub p hp).trans sub)
  exact ⟨Q, bundle, hQ.ends.le.trans hs, hsub, deg, leaf, hQ.ends, bundle.ends⟩

end Chvatal.Access
