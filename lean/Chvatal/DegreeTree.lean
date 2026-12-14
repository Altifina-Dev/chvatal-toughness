import Chvatal.DegreeTree.Bound
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Hasanvand's degree bound (Lemma 2.4)

We label the edges of a simple graph by its darts, using both directions
as parallel labels. Walks in an induced graph lift to walks on these labels.
After the degree-constrained selection, forgetting the labels preserves
connectivity and cannot increase degrees. Taking a spanning tree gives
the stated Mathlib graph conclusion.
-/

namespace Chvatal

open Finset SimpleGraph
open scoped Classical

namespace DegreeTree

open Conflict

variable {V : Type*} (G : SimpleGraph V)

def labels : Multigraph V G.Dart := ⟨fun e ↦ e.fst, fun e ↦ e.snd⟩

/-- The simple subgraph represented by a set of edge labels. -/
def graph (A : Finset G.Dart) : SimpleGraph V where
  Adj u v := ∃ e ∈ A, (e.fst = u ∧ e.snd = v) ∨ (e.snd = u ∧ e.fst = v)
  symm := ⟨by
    rintro u v ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inr h.symm⟩
    · exact ⟨e, he, Or.inl h.symm⟩⟩
  loopless := ⟨by
    rintro v ⟨e, _, h | h⟩
    · exact e.fst_ne_snd (h.1.trans h.2.symm)
    · exact e.snd_ne_fst (h.1.trans h.2.symm)⟩

lemma graph_le (A : Finset G.Dart) : graph G A ≤ G := by
  rintro x y ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact e.adj
  · exact e.adj.symm

lemma graph_connected [Nonempty V] {A : Finset G.Dart}
    (h : (labels G).Spans A) : (graph G A).Connected := by
  constructor
  intro u v
  induction h u v with
  | refl => exact Reachable.rfl
  | @edge e he =>
    have hadj : (graph G A).Adj e.fst e.snd := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    exact hadj.reachable
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

lemma graph_degree [DecidableEq V] {A : Finset G.Dart} {T : SimpleGraph V}
    (ht : T ≤ graph G A) (v : V) :
    (T.neighborSet v).ncard ≤ (labels G).deg A v := by
  let F (e : G.Dart) := if e.fst = v then e.snd else e.fst
  let D := A.filter ((labels G).Touch v)
  have hs : T.neighborSet v ⊆ (↑(D.image F) : Set V) := by
    intro w hw
    obtain ⟨e, he, h | h⟩ := ht (show T.Adj v w from hw)
    · exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, Or.inl h.1⟩, by simp [F, h.1, h.2]⟩
    · have hne : e.fst ≠ v := fun h' ↦ e.fst_ne_snd (h'.trans h.1.symm)
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, Or.inr h.1⟩, by
        unfold F
        rw [ite_eq_right hne, h.2]⟩
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at hc
  exact hc.trans card_image_le

variable [Fintype V]

/-- Passing to the graph on surviving labels adds only the isolates
corresponding to vertices of S. -/
lemma count_away (S : Finset V) :
    (labels G).count ((labels G).away univ S) ≤
      Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent + S.card := by
  let L := labels G
  let A := L.away univ S
  let U := (↑S : Set V)ᶜ
  let H := G.induce U
  have hh : ∀ (u v : U), H.Reachable u v → L.comp A u = L.comp A v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u w v h _ ih =>
      have h' : G.Adj u.val w.val := h
      let e : G.Dart := ⟨(u.val, w.val), h'⟩
      have he : e ∈ A :=
        Multigraph.mem_away.mpr ⟨mem_univ _, u.property, w.property⟩
      exact (L.comp_eq.mpr (.edge he)).trans ih
  let r : H.ConnectedComponent → L.Components A :=
    Quot.lift (fun u : U ↦ L.comp A u.val) (fun u v ↦ hh u v)
  let f : H.ConnectedComponent ⊕ ↥S → L.Components A :=
    Sum.elim r (fun v ↦ L.comp A v.val)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨v, rfl⟩ := L.comp_surjective A q
    by_cases h : v ∈ S
    · exact ⟨Sum.inr ⟨v, h⟩, rfl⟩
    · exact ⟨Sum.inl (H.connectedComponentMk ⟨v, h⟩), rfl⟩
  have := Fintype.ofFinite H.ConnectedComponent
  have hc := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe,
    Nat.card_eq_fintype_card (α := L.Components A)] at hc
  exact hc

end DegreeTree

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The deletion criterion for a spanning tree of bounded degree,
with natural number degree bounds. -/
theorem exists_degree_bounded_tree (G : SimpleGraph V) (g : V → ℕ) (hg : ∀ v, 2 ≤ g v)
    (hdel : ∀ S : Finset V, Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent ≤
      1 + ∑ v ∈ S, (g v - 2)) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, (T.neighborSet v).ncard ≤ g v := by
  obtain ⟨A, hspan, _, hdeg⟩ := (DegreeTree.labels G).exists_degree_tree g hg
    (fun S ↦ (DegreeTree.count_away G S).trans (Nat.add_le_add_right (hdel S) _))
  obtain ⟨T, ht, htree⟩ := (DegreeTree.graph_connected G hspan).exists_isTree_le
  exact ⟨T, ht.trans (DegreeTree.graph_le G A), htree,
    fun v ↦ (DegreeTree.graph_degree G ht v).trans (hdeg v)⟩

/-- Hasanvand, in the form of Lemma 2.4. The spanning tree is a simple
graph on the original vertex type, below G in the edge order. -/
theorem hasanvand (G : SimpleGraph V) (g : V → ℤ) (hg : ∀ v, 2 ≤ g v)
    (hdel : ∀ S : Finset V,
      (Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent : ℤ) ≤
        1 + ∑ v ∈ S, (g v - 2)) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, (T.degree v : ℤ) ≤ g v := by
  let k (v : V) := (g v).toNat
  have hk : ∀ v, 2 ≤ k v := by
    intro v
    have := hg v
    unfold k
    omega
  have hsum : ∀ S : Finset V, Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent ≤
      1 + ∑ v ∈ S, (k v - 2) := by
    intro S
    apply Int.ofNat_le.mp
    rw [Int.natCast_add, Nat.cast_sum]
    have heq : ∀ v, ((k v - 2 : ℕ) : ℤ) = g v - 2 := by
      intro v
      have := hg v
      unfold k
      omega
    simp only [heq, Int.natCast_one]
    exact hdel S
  obtain ⟨T, ht, htree, hdeg⟩ := exists_degree_bounded_tree G k hk hsum
  refine ⟨T, ht, htree, fun v ↦ ?_⟩
  have h := hdeg v
  rw [ncard_neighborSet] at h
  have := hg v
  unfold k at h
  omega

end Chvatal
