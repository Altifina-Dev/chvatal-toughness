import Chvatal.Access.Doubling

/-!
# Allocating the 411 trees

The numbering here starts at zero. Trees 0 to 8 perform the doubling
rounds, tree 9 absorbs a small group, and trees 10 to 409 join the
large groups. Tree 410 pairs the unused exits.
-/

namespace Chvatal.Access

open SimpleGraph

universe u v

variable {V : Type u} {I : Type v} {G F : SimpleGraph V} {X E S T : Set V}

structure ExitSystem (G : SimpleGraph V) (X E : Set V) where
  core : Fin 411 → Set V
  tree : ∀ i, ExitTree G X (core i)
  separate : Pairwise fun i j ↦ Disjoint (core i) (core j)
  inside : ∀ i, core i ⊆ E
  avoid : Disjoint X E

namespace Supply

variable {W : I → Rooted G} {D : Reserved G E (Fin 411)} (C : Supply W S T D F)

def system [Finite V] (he : Disjoint S E) : ExitSystem G (exits C.choice) E where
  core := fun j ↦ (D.tree j).verts
  tree := C.exitTree
  separate := D.separate
  inside := D.contained
  avoid := he.mono_left (by
    rintro z ⟨b, hb⟩
    exact (C.choice b).inside_first ((C.choice b).item.switch.exits_subset hb))

end Supply

namespace ExitSystem

variable (P : ExitSystem G X E)

def area (n : ℕ) : Set V :=
  {z | ∃ j : Fin 411, n ≤ j.val ∧ j.val < 410 ∧ z ∈ P.core j}

lemma subset (n) : P.area n ⊆ E := by
  rintro z ⟨j, _, _, h⟩
  exact P.inside j h

lemma split (j : Fin 411) (hj : j.val < 410) :
    P.area j = P.core j ∪ P.area (j.val + 1) := by
  ext z
  constructor
  · rintro ⟨i, hi, hi', hz⟩
    rcases hi.eq_or_lt with he | h
    · exact .inl (Fin.ext he.symm ▸ hz)
    · exact .inr ⟨i, h, hi', hz⟩
  · rintro (hz | ⟨i, hi, hi', hz⟩)
    · exact ⟨j, le_rfl, hj, hz⟩
    · exact ⟨i, by omega, hi', hz⟩

lemma fresh (j : Fin 411) : Disjoint (P.core j) (P.area (j.val + 1)) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hz ⟨i, hi, _, hw⟩
  exact Set.disjoint_left.mp (P.separate (by omega : j ≠ i)) hz hw

lemma fresh_last : Disjoint (P.area 0) (P.core 410) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨j, _, hj, hz⟩ hw
  exact Set.disjoint_left.mp (P.separate (by omega : j ≠ 410)) hz hw

variable [Finite V]

lemma stages (join : Full.{u,v} G X (P.area 10) 512) : Ready.{u,v} G X (P.area 0) 1 := by
  have catchup : Ready.{u,v} G X (P.area 9) (2^9) := by
    rw [show P.area 9 = P.core 9 ∪ P.area 10 from P.split 9 (by decide)]
    exact join.catch_up (P.tree 9) (P.avoid.mono_right (Set.union_subset
      (P.inside 9) (P.subset 10))) (P.fresh 9)
  have step (i : ℕ) (hi : i ≤ 9) : Ready.{u,v} G X (P.area i) (2^i) := by
    induction hi using Nat.decreasingInduction with
    | self => exact catchup
    | of_succ j hj ih =>
      let k : Fin 411 := ⟨j, by omega⟩
      have he : P.area j = P.core k ∪ P.area (j+1) := P.split k (by unfold k; simp; omega)
      rw [he]
      rw [pow_succ'] at ih
      exact ih.step (P.tree k) (P.avoid.mono_right (Set.union_subset
        (P.inside k) (P.subset _))) (P.fresh k)
  exact step 0 (by decide)

theorem finish [Finite I] (U : I → Set V) (h : Groups X U)
    (hu : pool U = X) (even : Even X.ncard) (join : Full.{u,v} G X (P.area 10) 512) :
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ pairedEnds Q = X ∧ Joins U Q := by
  obtain ⟨Q, hQ, hj⟩ := P.stages join I U h (fun i _ _ ↦ .inl (h.minimum i))
  have hev : Even (X \ pairedEnds Q).ncard := by
    have ha := hQ.even
    have hc := Set.ncard_sdiff_add_ncard_of_subset hQ.ends
    rw [Nat.even_iff] at ha even ⊢
    omega
  obtain ⟨R, hR, he, _⟩ := (P.tree 410).pair Set.sdiff_subset hev
  have hin := Set.union_subset (P.subset 0) (P.inside 410)
  have hd : Disjoint (pairedEnds Q) (pairedEnds R) := by rw [he]; exact Set.disjoint_sdiff_right
  have all : pairedEnds (Q ∪ R) = X := by
    rw [pairedEnds_union, he, Set.union_sdiff_cancel hQ.ends]
  exact ⟨Q ∪ R, (hQ.union hR (P.avoid.mono_right hin) P.fresh_last hd).enlarge hin, all,
    all.le.trans hu.ge, fun c hc ha ↦ hj.connected c hc (fun p hp ↦ ha p (.inl hp))⟩

end ExitSystem

end Chvatal.Access
