import Chvatal.Access.Pairing

/-!
# Combining pairings from different trees

A bundle records paths with ends among X and nonempty interiors in E.
It allows some exits to remain unused. Different trees contribute
disjoint bundles whenever they use disjoint ends.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V I J : Type*} {G F : SimpleGraph V} {X E E' S T : Set V}
    {Q R : Set (SwitchPath G)} {D : Set V}

lemma pairedEnds_union (Q R : Set (SwitchPath G)) :
    pairedEnds (Q ∪ R) = pairedEnds Q ∪ pairedEnds R := by
  ext z
  constructor
  · rintro ⟨p, hp, hz⟩
    exact hp.imp (fun h ↦ ⟨p, h, hz⟩) (fun h ↦ ⟨p, h, hz⟩)
  · rintro (⟨p, hp, hz⟩ | ⟨p, hp, hz⟩)
    · exact ⟨p, .inl hp, hz⟩
    · exact ⟨p, .inr hp, hz⟩

structure Bundle (X E : Set V) (Q : Set (SwitchPath G)) : Prop where
  finite : Q.Finite
  disjoint : Q.Pairwise fun p q ↦ Disjoint p.vertices q.vertices
  ends : pairedEnds Q ⊆ X
  internal : ∀ p ∈ Q, ∀ z ∈ p.vertices, z ∉ p.ends → z ∈ E
  long : ∀ p ∈ Q, 2 ≤ p.walk.length

namespace Bundle

lemma empty : Bundle X E (∅ : Set (SwitchPath G)) :=
  ⟨Set.finite_empty, by simp, by simp [pairedEnds], by simp, by simp⟩

lemma enlarge (h : Bundle X E Q) (he : E ⊆ E') : Bundle X E' Q :=
  ⟨h.finite, h.disjoint, h.ends, fun p hp z hz hn ↦ he (h.internal p hp z hz hn), h.long⟩

lemma union (h : Bundle X E Q) (g : Bundle X E' R)
    (hx : Disjoint X (E ∪ E')) (he : Disjoint E E')
    (ends : Disjoint (pairedEnds Q) (pairedEnds R)) :
    Bundle X (E ∪ E') (Q ∪ R) := by
  have sep (p) (hp : p ∈ Q) (q) (hq : q ∈ R) : Disjoint p.vertices q.vertices := by
    refine Set.disjoint_left.mpr fun z hz hw ↦ ?_
    by_cases h₁ : z ∈ p.ends
    · by_cases h₂ : z ∈ q.ends
      · exact Set.disjoint_left.mp ends ⟨p, hp, h₁⟩ ⟨q, hq, h₂⟩
      exact Set.disjoint_left.mp hx (h.ends ⟨p, hp, h₁⟩) (.inr (g.internal q hq z hw h₂))
    by_cases h₂ : z ∈ q.ends
    · exact Set.disjoint_left.mp hx (g.ends ⟨q, hq, h₂⟩) (.inl (h.internal p hp z hz h₁))
    exact Set.disjoint_left.mp he (h.internal p hp z hz h₁) (g.internal q hq z hw h₂)
  refine ⟨h.finite.union g.finite, ?_, ?_, ?_, ?_⟩
  · rintro p (hp | hp) q (hq | hq) hn
    · exact h.disjoint hp hq hn
    · exact sep p hp q hq
    · exact (sep q hq p hp).symm
    · exact g.disjoint hp hq hn
  · rw [pairedEnds_union]; exact Set.union_subset h.ends g.ends
  · rintro p (hp | hp) z hz hn
    · exact .inl (h.internal p hp z hz hn)
    · exact .inr (g.internal p hp z hz hn)
  · rintro p (hp | hp)
    · exact h.long _ hp
    · exact g.long _ hp

lemma even [Finite V] (h : Bundle X E Q) : Even (pairedEnds Q).ncard := by
  classical
  let := h.finite.fintype
  have he : pairedEnds Q = ⋃ p : Q, p.val.ends := by
    ext z
    rw [Set.mem_iUnion]
    exact ⟨by rintro ⟨p, hp, hz⟩; exact ⟨⟨p, hp⟩, hz⟩,
      by rintro ⟨p, hz⟩; exact ⟨p, p.property, hz⟩⟩
  have ht (p : Q) : p.val.ends.ncard = 2 := by
    change ({p.val.src, p.val.dst} : Set V).ncard = 2
    rw [Set.ncard_insert_of_notMem
      (show p.val.src ∉ ({p.val.dst} : Set V) from p.val.ne), Set.ncard_singleton]
  rw [he, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) (fun p q hn ↦
    (h.disjoint p.property q.property (fun e ↦ hn (Subtype.ext e))).mono
      p.val.ends_subset q.val.ends_subset), finsum_eq_sum_of_fintype]
  simp only [ht, Finset.sum_const, smul_eq_mul, mul_two]
  exact Even.add_self _

end Bundle

/-- Only connectivity on X and subcubic degree are used for pairing.
The original tree lives on E, and the exits X are attached as leaves. -/
structure ExitTree (G : SimpleGraph V) (X E : Set V) where
  graph : SimpleGraph V
  sub : graph ≤ G
  connected : ∀ x ∈ X, ∀ y ∈ X, graph.Reachable x y
  vertices : ∀ x y, graph.Adj x y → x ∈ E ∪ X
  degree : ∀ z, (graph.neighborSet z).ncard ≤ 3
  leaves : ∀ x ∈ X, (graph.neighborSet x).ncard ≤ 1
  nonadj : ∀ x ∈ X, ∀ y ∈ X, ¬ graph.Adj x y

namespace ExitTree

variable [Finite V] (A : ExitTree G X E)

lemma bundle (hQ : Pairs Q D) (sub : D ⊆ X) (inside : ∀ p ∈ Q, p.graph ≤ A.graph) :
    Bundle X E Q := by
  have ends : pairedEnds Q ⊆ X := hQ.ends.le.trans sub
  refine ⟨hQ.finite, hQ.disjoint, ends, ?_, ?_⟩
  · intro p hp z hz hn
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (p.degree_pos hz)
    refine (A.vertices z y (inside _ hp hy)).resolve_right fun hx ↦ ?_
    have hs : p.graph.neighborSet z ⊆ A.graph.neighborSet z := fun _ h ↦ inside _ hp h
    have := (Set.ncard_le_ncard hs).trans (A.leaves _ hx)
    rw [p.degree_internal hz hn] at this
    omega
  · intro p hp
    have h₀ : p.walk.length ≠ 0 := fun h ↦ p.ne (Walk.eq_of_length_eq_zero h)
    have h₁ : p.walk.length ≠ 1 := by
      intro h
      have hl : (p.inGraph (inside _ hp)).length = 1 := by
        rw [SwitchPath.inGraph, Walk.length_transfer, h]
      exact A.nonadj _ (ends ⟨p, hp, .inl rfl⟩) _ (ends ⟨p, hp, .inr rfl⟩)
        (Walk.adj_of_length_eq_one hl)
    omega

theorem pair (sub : D ⊆ X) (even : Even D.ncard) :
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ pairedEnds Q = D ∧
      ∀ p ∈ Q, p.graph ≤ A.graph := by
  obtain ⟨Q, hQ, inside⟩ := pair_leaves A.sub D even
    (fun x hx y hy ↦ A.connected x (sub hx) y (sub hy))
    A.degree (fun x hx ↦ A.leaves x (sub hx))
  exact ⟨Q, A.bundle hQ sub inside, hQ.ends, inside⟩

end ExitTree

namespace Supply

variable {W : I → Rooted G} {D : Reserved G E J} (C : Supply W S T D F)

def exitTree [Finite V] (j : J) : ExitTree G (exits C.choice) (D.tree j).verts where
  graph := (C.result j).spanningCoe
  sub := (C.result j).spanningCoe_le
  connected := by
    intro x hx y hy
    let i : (C.result j).coe →g (C.result j).spanningCoe := ⟨Subtype.val, fun h ↦ h⟩
    exact Reachable.map i ((C.isTree j).connected ⟨x, .inr hx⟩ ⟨y, .inr hy⟩)
  vertices := fun _ _ e ↦ (C.result j).edge_vert e
  degree := C.subcubic j
  leaves := by
    intro x hx
    change ((C.result j).neighborSet x).ncard ≤ 1
    rw [C.leaf j ⟨x, hx⟩, Set.ncard_singleton]
  nonadj := by
    intro x hx y hy e
    let a : exits C.choice := ⟨x, hx⟩
    have he : y ∈ (C.result j).neighborSet a.val := e
    rw [C.leaf] at he
    exact Set.disjoint_left.mp (C.attach j).separate
      ((C.attach j).subset ((C.attach j).allowed a)) ((show y = _ from he) ▸ hy)

end Supply

end Chvatal.Access
