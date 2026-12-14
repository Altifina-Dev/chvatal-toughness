import Chvatal.Cuts.Partition

/-!
# Weak and strong groups of labels

We use a slightly wider weak case. After removing the cover we only
ask that each connected set use an admissible number of labels. A
partition witnessing weakness in the manuscript always implies this.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {X V : Type*} {G : SimpleGraph V} {T H : SimpleGraph X} {U Y Z : Set X}
    {r j : ℕ} {cell : V → X}

def Small (G : SimpleGraph V) (cell : V → X) (r : ℕ) (D : Set V) :=
  ∀ W ⊆ D, (G.induce W).Connected → Fits X r (cell '' W).ncard

def Weak (G : SimpleGraph V) (cell : V → X) (r j : ℕ) (U : Set X) :=
  ∃ C ⊆ cell ⁻¹' U, C.ncard ≤ 2*j ∧ Small G cell r ((cell ⁻¹' U) \ C)

/-- If two mutually anticomplete sets each satisfy the size restriction,
then so does their union. -/
lemma Small.union {D E : Set V} (hd : Small G cell r D) (he : Small G cell r E)
    (h : Disjoint (neighbors G D) E) : Small G cell r (D ∪ E) := by
  intro W hw hc
  by_cases hn : (W ∩ D).Nonempty
  · obtain ⟨x,hx,hx'⟩ := hn
    refine hd W ?_ hc
    intro y hy
    let L : Set W := Subtype.val ⁻¹' D
    refine mem_of_closed (A := L) ?_ hx' (hc ⟨x,hx⟩ ⟨y,hy⟩)
    intro a ha b e
    exact (hw b.property).resolve_right (fun hb ↦
      Set.disjoint_left.mp h ⟨a.val,ha,e⟩ hb)
  · exact he W (fun x hx ↦ (hw hx).resolve_left (fun hxd ↦ hn ⟨x,hx,hxd⟩)) hc

lemma small_of_pieces {I : Type*} {D C : I → Set V} {W : Set V}
    (hd : ∀ i, Small G cell r (D i \ C i)) (hp : Outside.Pieces G D C W) :
    Small G cell r W := by
  induction hp with
  | empty =>
    intro W hw _
    have := Set.eq_empty_of_subset_empty hw
    simp [this,Fits]
  | @add A B i _ hs _ hn ih =>
    exact ih.union (fun W hw ↦ hd i W (hw.trans hs)) hn

abbrev Marks (cell : V → X) (U : Set X) := ↥(cell ⁻¹' U)

def atom (T : SimpleGraph X) (cell : V → X) (U : Set X) (x : Marks cell U) : Atom T U :=
  (T.induce U).connectedComponentMk ⟨cell x.val, x.property⟩

variable [Finite X] [Finite V]

theorem strong_of_not_weak (T : SimpleGraph X) (hn : ¬ Weak G cell r j U) :
    Strong (G.induce (cell ⁻¹' U)) (atom T cell U) (targets T U r) j := by
  intro p hp S hs
  by_contra! h
  simp only [targets,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hp
  apply hn
  refine ⟨Subtype.val '' S, ?_, ?_, ?_⟩
  · rintro x ⟨y,_,rfl⟩
    exact y.property
  · exact (Set.ncard_image_le).trans hs
  intro W hw hc
  let f : W → Marks cell U := fun x ↦ ⟨x.val,(hw x.property).1⟩
  have hf (x : W) : f x ∉ S := fun he ↦ (hw x.property).2 ⟨f x,he,rfl⟩
  obtain ⟨x⟩ := hc.nonempty
  let C := p (atom T cell U (f x))
  let L : Set W := {u | p (atom T cell U (f u)) = C}
  have hh (u : W) : u ∈ L := by
    refine mem_of_closed (A := L) ?_ rfl (hc x u)
    intro a ha b e
    exact (h (f a) (hf a) (f b) (hf b) e).symm.trans ha
  have he : cell '' W ⊆ Subtype.val '' part p C := by
    rintro v ⟨u,hu,rfl⟩
    exact ⟨⟨cell u,(hw hu).1⟩,hh ⟨u,hu⟩,rfl⟩
  exact (hp C).mono ((Set.ncard_le_ncard he).trans (Set.ncard_image_le))

end Chvatal.Cuts
