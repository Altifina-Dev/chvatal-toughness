import Chvatal.Strands.Chain
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distance layers in graphs of maximum degree two

From a vertex of positive distance one edge leads back. At most one
edge can lead to the next layer, so every layer has at most two vertices.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y : V} {n : ℕ}

def Near (G : SimpleGraph V) (n : ℕ) (x y : V) :=
  G.Reachable x y ∧ G.dist x y ≤ n

lemma Near.refl (G : SimpleGraph V) (n : ℕ) (x : V) : Near G n x x :=
  ⟨Reachable.rfl,by simp⟩

lemma Near.symm (h : Near G n x y) : Near G n y x :=
  ⟨h.1.symm,by rw [dist_comm]; exact h.2⟩

lemma Near.mono {m : ℕ} (h : Near G n x y) (hn : n ≤ m) : Near G m x y :=
  ⟨h.1,h.2.trans hn⟩

lemma Near.trans {z : V} {m : ℕ} (h : Near G n x y) (h' : Near G m y z) :
    Near G (n+m) x z :=
  ⟨h.1.trans h'.1,(h.1.dist_triangle_left _).trans (Nat.add_le_add h.2 h'.2)⟩

lemma near_adj (h : G.Adj x y) : Near G 1 x y :=
  ⟨h.reachable,(dist_eq_one_iff_adj.mpr h).le⟩

lemma previous (h : G.dist x y = n+1) :
    ∃ z, G.Adj y z ∧ G.Reachable x z ∧ G.dist x z = n := by
  rw [dist_comm] at h
  obtain ⟨p,hp⟩ := exists_walk_of_dist_ne_zero (show G.dist y x ≠ 0 by omega)
  cases p with
  | nil => simp at h
  | cons e p =>
    have ht := e.reachable.dist_triangle_left x
    rw [dist_eq_one_iff_adj.mpr e] at ht
    rw [Walk.length_cons] at hp
    have := dist_le p
    exact ⟨_,e,p.reachable.symm,by rw [dist_comm]; omega⟩

variable [Fintype V] [DecidableEq V]

noncomputable def layer (G : SimpleGraph V) (x : V) (n : ℕ) :=
  {y ∈ (univ : Finset V) | G.Reachable x y ∧ G.dist x y = n}

noncomputable def ball (G : SimpleGraph V) (x : V) (n : ℕ) :=
  {y ∈ (univ : Finset V) | Near G n x y}

lemma mem_layer : y ∈ layer G x n ↔ G.Reachable x y ∧ G.dist x y = n := by
  simp [layer]

omit [DecidableEq V] in
lemma mem_ball : y ∈ ball G x n ↔ Near G n x y := by simp [ball]

lemma layer_bound (h : Linear G) (x : V) (n : ℕ) : (layer G x n).card ≤ 2 := by
  induction n with
  | zero =>
    have hh : layer G x 0 ⊆ {x} := by
      intro y hy
      obtain ⟨hr,hd⟩ := mem_layer.mp hy
      exact mem_singleton.mpr (hr.dist_eq_zero_iff.mp hd).symm
    exact (card_le_card hh).trans (by simp)
  | succ n ih =>
    cases n with
    | zero =>
      have hh : (layer G x 1 : Set V) ⊆ G.neighborSet x :=
        fun _ hy ↦ dist_eq_one_iff_adj.mp (mem_layer.mp hy).2
      simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard hh).trans (h x)
    | succ n =>
      let S (v : V) := {y ∈ layer G x (n+1+1) | G.Adj v y}
      have hs : layer G x (n+1+1) ⊆ (layer G x (n+1)).biUnion S := by
        intro y hy
        obtain ⟨z,e,hr,hd⟩ := previous (mem_layer.mp hy).2
        exact mem_biUnion.mpr ⟨z,mem_layer.mpr ⟨hr,hd⟩,mem_filter.mpr ⟨hy,e.symm⟩⟩
      have hh (v : V) (hv : v ∈ layer G x (n+1)) : (S v).card ≤ 1 := by
        obtain ⟨z,e,_,hz⟩ := previous (mem_layer.mp hv).2
        have hn : z ∉ S v := by
          intro h
          have hd := (mem_layer.mp (mem_filter.mp h).1).2
          omega
        have hi : (↑(insert z (S v)) : Set V) ⊆ G.neighborSet v := by
          intro y hy
          rcases mem_insert.mp hy with rfl|hs
          · exact e
          · exact (mem_filter.mp hs).2
        have hc := (Set.ncard_le_ncard hi).trans (h v)
        rw [Set.ncard_coe_finset,card_insert_of_notMem hn] at hc
        omega
      apply (card_le_card hs).trans
      apply card_biUnion_le.trans
      exact (sum_le_sum hh).trans (by simpa using ih)

end Chvatal.Covers
