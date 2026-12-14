import Chvatal.MakeSwitch.Growth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Finset.Nat

/-!
# Deleting a shortest access

The intersection of a shortest path with any ball of radius r contains
at most 2r + 1 vertices. Thus a search from the leaves pays only for the
part of the access close to its root, independently of the full length.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a v : V} {r h m : ℕ}
  {C : G.Walk a a} {A : G.Walk v a}

/-- Start the cycle at a closest vertex. The resulting access is geodesic
in the ambient graph and meets the cycle only at that vertex. -/
theorem closest_access (R : Rim C m) (near : ∃ z ∈ C.support, ∃ p : G.Walk v z, p.length ≤ r) :
    ∃ b, ∃ D : G.Walk b b, Rim D m ∧ (∀ x, x ∈ D.support ↔ x ∈ C.support) ∧
      ∃ Q : G.Walk v b, Q.length ≤ r ∧ Q.length = G.dist v b ∧
        ∀ x, x ∈ Q.support → x ∈ D.support → x = b := by
  classical
  obtain ⟨z, hz, p, hl⟩ := near
  let good (n : ℕ) := ∃ x ∈ C.support, ∃ q : G.Walk v x, q.length = n
  have hn : ∃ n, good n := ⟨p.length, z, hz, p, rfl⟩
  obtain ⟨b, hb, Q, hQ⟩ := Nat.find_spec hn
  have hmin (x) (hx : x ∈ C.support) (q : G.Walk v x) : Q.length ≤ q.length :=
    hQ.trans_le (Nat.find_min' hn ⟨x, hx, q, rfl⟩)
  obtain ⟨q, hq⟩ := Q.reachable.exists_walk_length_eq_dist
  refine ⟨b, C.rotate b hb, ⟨R.cycle.rotate _, by rw [Walk.length_rotate, R.length]⟩,
    fun x ↦ C.mem_support_rotate_iff _ _, Q, (hmin z hz p).trans hl,
    le_antisymm ((hmin b hb q).trans_eq hq) (dist_le _), ?_⟩
  intro x hx hx'
  rw [Walk.mem_support_rotate_iff] at hx'
  by_contra he
  exact (Q.length_takeUntil_lt_length hx he).not_ge (hmin x hx' (Q.takeUntil x hx))

/-- Count a set of vertices on the access, each within r edges of z. -/
theorem geodesic_count (hg : A.length = G.dist v a) (z : V) (r : ℕ) (U : Set V)
    (hu : ∀ x ∈ U, x ∈ A.support) (hr : ∀ x ∈ U, ∃ p : G.Walk z x, p.length ≤ r) :
    U.ncard ≤ 2 * r + 1 := by
  classical
  let J := Finset.Icc (G.dist v z - r) (G.dist v z + r)
  have hs : U ⊆ A.getVert '' (J : Set ℕ) := by
    intro x hx
    obtain ⟨p, hp⟩ := hr x hx
    have h₁ := p.reachable.dist_triangle_right v
    have h₂ := p.reachable.symm.dist_triangle_right v
    rw [dist_comm (u := x) (v := z)] at h₂
    have hd := dist_le p
    have ha := hu x hx
    have he := length_eq_dist_of_subwalk hg (A.isSubwalk_takeUntil ha)
    refine ⟨(A.takeUntil x ha).length, Finset.mem_Icc.mpr ?_, A.getVert_length_takeUntil ha⟩
    omega
  calc
    _ ≤ (A.getVert '' (J : Set ℕ)).ncard := Set.ncard_le_ncard hs
    _ ≤ (J : Set ℕ).ncard := Set.ncard_image_le
    _ ≤ _ := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- Deleting the shortest access costs at most three neighbors at a vertex. -/
lemma lost_neighbors (hg : A.length = G.dist v a) (z : V) :
    {x | x ∈ A.support ∧ G.Adj z x}.ncard ≤ 3 :=
  geodesic_count hg z 1 _ (fun _ hx ↦ hx.1) (fun _ hx ↦ ⟨hx.2.toWalk, le_rfl⟩)

def forbidden (C : G.Walk a a) (A : G.Walk v a) : Set V :=
  {z | z ∈ A.support ∨ z ∈ C.support}

variable [Fintype V] {Z X U : Set V}

/-- Bound the deleted part of the closed neighborhood of U. The points
of U can be reached in i steps from leaves at distance at most h from z. -/
theorem lost_step (hg : A.length = G.dist v a) (C : G.Walk a a)
    (Z : Set V) (z : V) (i : ℕ)
    (hx : ∀ x ∈ X, ∃ p : G.Walk z x, p.length ≤ h)
    (hu : ∀ u ∈ U, Near G X i u) :
    (step G Z U).ncard ≤ (step G (Z \ forbidden C A) U).ncard +
      (C.length + 1) + (2 * (h + i + 1) + 1) := by
  let B := {x | x ∈ step G Z U ∧ x ∈ A.support}
  have near (u) (hU : u ∈ U) : ∃ p : G.Walk z u, p.length ≤ h + i := by
    obtain ⟨x, hX, p, hp⟩ := hu u hU
    obtain ⟨q, hq⟩ := hx x hX
    exact ⟨q.append p, by rw [Walk.length_append]; omega⟩
  have hb : B.ncard ≤ 2 * (h + i + 1) + 1 := by
    refine geodesic_count hg z _ B (fun _ h ↦ h.2) ?_
    rintro x ⟨⟨_, hx' | ⟨u, hu', e⟩⟩, _⟩
    · obtain ⟨p, hp⟩ := near x hx'
      exact ⟨p, by omega⟩
    · obtain ⟨p, hp⟩ := near u hu'
      exact ⟨p.concat e, by rw [Walk.length_concat]; omega⟩
  have hs : step G Z U ⊆ (step G (Z \ forbidden C A) U ∪ {x | x ∈ C.support}) ∪ B := by
    intro x h
    by_cases ha : x ∈ A.support
    · exact .inr ⟨h, ha⟩
    by_cases hc : x ∈ C.support
    · exact .inl (.inr hc)
    exact .inl (.inl ⟨⟨h.1, fun h' ↦ h'.elim ha hc⟩, h.2⟩)
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add le_rfl
      (ncard_support_le C))) hb))

/-- It suffices to check a numerical lower bound on full neighborhoods
in Z before removing either the cycle or its access. -/
def Growth.Ample (B : Growth) (G : SimpleGraph V) (Z : Set V) (g h : ℕ) : Prop :=
  ∀ i < B.steps, ∀ U ⊆ Z, U.ncard = B.size i →
    B.size (i + 1) + B.discard (i + 1) + (g + 1) + (2 * (h + i + 1) + 1) ≤
      (step G Z U).ncard

lemma Growth.Ample.expands {B : Growth} (hg : A.length = G.dist v a)
    (hz : B.Ample G Z C.length h) (z : V)
    (hx : ∀ x ∈ X, ∃ p : G.Walk z x, p.length ≤ h)
    (hX : X ⊆ Z \ forbidden C A) (hn : B.size 0 + B.discard 0 ≤ X.ncard) :
    B.Expands G (Z \ forbidden C A) X := by
  refine ⟨hX, hn, ?_⟩
  intro i hi U hU hsize hnear
  have h₁ := hz i hi U (fun x hx ↦ (hU hx).1) hsize
  have h₂ := lost_step hg C Z z i hx hnear
  omega

end Chvatal.MakeSwitch
