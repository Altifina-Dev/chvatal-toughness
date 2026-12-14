import Chvatal.Covers.Glue
import Chvatal.Strands.Edit

/-! # The graph obtained by two changes -/

namespace Chvatal.Covers

open SimpleGraph Strands
open scoped Classical

variable {V : Type*} {G H K D : SimpleGraph V} {X Y : Set V} {a : ℕ}

def patch (H K : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj v w := (v ∈ X ∧ w ∈ X ∧ H.Adj v w) ∨ (¬(v ∈ X ∧ w ∈ X) ∧ K.Adj v w)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ .inl ⟨h.2.1,h.1,h.2.2.symm⟩)
    (fun h ↦ .inr ⟨fun e ↦ h.1 e.symm,h.2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h ↦ h.2.2.ne rfl) (fun h ↦ h.2.ne rfl)⟩

lemma patch_right (H K : SimpleGraph V) (X : Set V) :
    Edit K (patch H K X) X := by
  intro v hv
  ext w
  simp [mem_neighborSet,patch,hv]

lemma patch_left (h : Edit G H X) (k : Edit G K Y) :
    Edit H (patch H K X) Y := by
  intro v hv
  ext w
  rw [mem_neighborSet,mem_neighborSet]
  by_cases hh : v ∈ X ∧ w ∈ X
  · exact ⟨fun he ↦ .inl ⟨hh.1,hh.2,he⟩,
      fun he ↦ he.elim (fun h ↦ h.2.2) (fun h ↦ (h.1 hh).elim)⟩
  have he : G.Adj v w ↔ H.Adj v w := by
    rcases not_and_or.mp hh with h'|h'
    · exact h.adj h'
    · exact ⟨fun e ↦ ((h.adj h').mp e.symm).symm,fun e ↦ ((h.adj h').mpr e.symm).symm⟩
  have he' := he.symm.trans (k.adj hv)
  exact ⟨fun e ↦ .inr ⟨hh,he'.mp e⟩,
    fun e ↦ e.elim (fun h ↦ (hh ⟨h.1,h.2.1⟩).elim) (fun h ↦ he'.mpr h.2)⟩

noncomputable abbrev deg (G : SimpleGraph V) (v : V) := (G.neighborSet v).ncard

structure Combined (G H K D : SimpleGraph V) (X Y : Set V) : Prop where
  left : Edit H D Y
  right : Edit K D X
  sum : ∀ v, deg D v + deg G v = deg H v + deg K v

structure Setup (V : Type*) where
  graph : SimpleGraph V
  fixed : SimpleGraph V
  demand : V → ℕ
  radius : ℕ
  bound : ∀ v, demand v ≤ 2

structure Legal (T : Setup V) (G : SimpleGraph V) : Prop where
  sub : G ≤ T.graph
  keep : T.fixed ≤ G
  safe : Safe G T.radius

variable {T : Setup V}

theorem Legal.pair [Finite V] (hl : Legal T H) (hr : Legal T K)
    (hx : Edit G H X) (hy : Edit G K Y) (ha : Apart G T.radius X Y) :
    ∃ D, Legal T D ∧ Combined G H K D X Y := by
  let D := patch H K X
  have he := patch_left hx hy
  have hf := patch_right H K X
  refine ⟨D,⟨?_,?_,hl.safe.merge hr.safe ha hx he hf⟩,he,hf,?_⟩
  · intro v w e
    exact e.elim (fun h ↦ hl.sub h.2.2) (fun h ↦ hr.sub h.2)
  · intro v w e
    by_cases h : v ∈ X ∧ w ∈ X
    · exact .inl ⟨h.1,h.2,hl.keep e⟩
    · exact .inr ⟨h,hr.keep e⟩
  · intro v
    unfold deg D
    by_cases h : v ∈ X
    · have h' := Set.disjoint_left.mp ha.disjoint h
      rw [← he v h',hy v h']
    · rw [← hf v h,hx v h,add_comm]

end Chvatal.Covers
