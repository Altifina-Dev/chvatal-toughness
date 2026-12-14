import Chvatal.Strands.Chain
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Choosing consistent cuts

Give each vertex of degree two a private incident edge. Hall's condition
follows by counting incidences, since each vertex requests from two
edges and each edge is requested by at most two vertices.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def full (G : SimpleGraph V) := {v | (G.neighborSet v).ncard = 2}

structure Direction (G : SimpleGraph V) where
  next : V → V
  edge : ∀ v ∈ full G, G.Adj v (next v)
  forward : ∀ v ∈ full G, next v ∈ full G → next (next v) ≠ v

noncomputable def choices (G : SimpleGraph V) (x : V) :=
  (G.neighborSet x).toFinset.image (fun y ↦ ({x,y} : Finset V))

lemma choices_card {x : V} (hx : x ∈ full G) : (choices G x).card = 2 := by
  unfold choices
  rw [card_image_of_injOn]
  · change (G.neighborSet x).ncard = 2 at hx
    rwa [← Set.ncard_coe_finset,Set.coe_toFinset]
  · intro y hy z _ he
    change ({x,y} : Finset V) = {x,z} at he
    have hh : y ∈ ({x,z} : Finset V) := by rw [← he]; simp
    have hne : G.Adj x y := Set.mem_toFinset.mp hy
    exact mem_singleton.mp ((mem_insert.mp hh).resolve_left hne.ne.symm)

lemma orient (G : SimpleGraph V) : Nonempty (Direction G) := by
  let R (v : full G) := choices G v.val
  have hall (U : Finset (full G)) : U.card ≤ (U.biUnion R).card := by
    let T := U.biUnion R
    let rel (v : full G) (B : Finset V) := v.val ∈ B
    have low (v : full G) (hv : v ∈ U) : 2 ≤ (T.bipartiteAbove rel v).card := by
      rw [← choices_card v.property]
      apply card_le_card
      intro B hB
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,hB⟩,?_⟩
      obtain ⟨y,_,rfl⟩ := mem_image.mp hB
      exact mem_insert_self _ _
    have high (B : Finset V) (hb : B ∈ T) : (U.bipartiteBelow rel B).card ≤ 2 := by
      have hh : B.card ≤ 2 := by
        obtain ⟨v,_,hv⟩ := mem_biUnion.mp hb
        obtain ⟨y,_,rfl⟩ := mem_image.mp hv
        exact (card_insert_le _ _).trans (by simp)
      apply le_trans _ hh
      exact card_le_card_of_injOn Subtype.val (fun _ hi ↦ (mem_filter.mp hi).2)
        Subtype.val_injective.injOn
    have := card_mul_le_card_mul rel low high
    change U.card ≤ T.card
    omega
  obtain ⟨k,hk,hk'⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  have hh (v : full G) : ∃ y, G.Adj v.val y ∧ ({v.val,y} : Finset V) = k v := by
    obtain ⟨y,hy,he⟩ := mem_image.mp (hk' v)
    exact ⟨y,Set.mem_toFinset.mp hy,he⟩
  choose f hf he using hh
  let g (v : V) := if hv : v ∈ full G then f ⟨v,hv⟩ else v
  have hg (v : V) (hv : v ∈ full G) : g v = f ⟨v,hv⟩ := by unfold g; rw [dite_eq_left hv]
  have hi (v : V) (hv : v ∈ full G) : G.Adj v (g v) := by
    rw [hg v hv]
    exact hf ⟨v,hv⟩
  refine ⟨g,hi,?_⟩
  intro v hv hu hn
  have eq (x : V) (hx : x ∈ full G) : k ⟨x,hx⟩ = {x,g x} := by
    rw [hg x hx]
    exact (he _).symm
  have h : k ⟨v,hv⟩ = k ⟨g v,hu⟩ := by
    rw [eq v hv,eq (g v) hu,hn,pair_comm]
  exact (hi v hv).ne (congrArg Subtype.val (hk h))

end Chvatal.Covers
