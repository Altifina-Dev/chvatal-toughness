import Chvatal.Cells.Construction

/-!
# Charges for the end marks of projected edges

A path from an end mark up to its cell root is charged only at its
nonshallow marks. Each such mark accounts for its whole block.
The two incidence estimates use respectively the depth of a mark and
the number of descendants of the unique owner of a charged vertex.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph Relation
open scoped Classical

namespace Forest

variable {V : Type*} (F : Forest V)

def ancestors (X : Finset V) (x : V) : Finset V :=
  X.filter fun y => ReflTransGen (F.Step X) x y

theorem ancestor_bound (X : Finset V) (x : V) :
    (F.ancestors X x).card ≤ F.depth x + 1 := by
  by_cases hx : F.parent x = x
  · have hs : F.ancestors X x ⊆ {x} := by
      intro y hy
      rcases (mem_filter.mp hy).2.cases_head with rfl | ⟨z, ⟨_, hz, hn⟩, _⟩
      · exact mem_singleton_self _
      · exact (hn (hz.symm.trans hx)).elim
    exact (card_le_card hs).trans (by simp)
  have hs : F.ancestors X x ⊆ insert x (F.ancestors X (F.parent x)) := by
    intro y hy
    obtain ⟨hy', hy''⟩ := mem_filter.mp hy
    rcases hy''.cases_head with he | ⟨z, ⟨_, rfl, _⟩, hz⟩
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hy', hz⟩))
  have hh := ancestor_bound X (F.parent x)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (hh.trans (F.decreases x hx)) 1))
termination_by F.depth x
decreasing_by exact F.decreases x hx

end Forest

namespace Links.Division

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links G R Z d} {B : I → Finset V} (A : L.Division s B)

def path (x : R) : Finset R := A.centers.forest.ancestors (A.cells.part x) x

def charge (x : R) : Finset V := (A.path x \ A.shallow).biUnion L.block

def cost (i : I) (x : R) : ℝ := ((A.charge x ∩ B i).card : ℝ)

theorem charge_card (x : R) :
    (A.charge x).card ≤ (coverRadius d s + 1) * (d + 1) := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun y _ => L.block_card y)).trans ?_)
  exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans
    ((A.centers.forest.ancestor_bound _ _).trans
      (Nat.add_le_add_right (A.centers.level_le_cover _) 1)))

theorem charge_log (x : R) :
    ((A.charge x).card : ℝ) ≤ (1.002 * scale d s + 1) * ((d : ℝ) + 1) := by
  refine (Nat.cast_le.mpr (A.charge_card x)).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (add_le_add_left A.centers.depth _) (by positivity)

theorem mem_charge {x : R} {v : V} (hv : v ∈ A.charge x) :
    ∃ y ∉ A.shallow, v ∈ L.block y ∧ x ∈ A.descendants (A.cells.part y) y := by
  obtain ⟨y, hy, hv⟩ := mem_biUnion.mp hv
  obtain ⟨hy', hy''⟩ := mem_sdiff.mp hy
  obtain ⟨hpart, hpath⟩ := mem_filter.mp hy'
  refine ⟨y, hy'', hv, ?_⟩
  rw [A.cells.part_eq_of_mem (A.cells.part_mem.mpr (mem_univ x)) hpart]
  exact mem_filter.mpr ⟨A.cells.mem_part (mem_univ _), hpath⟩

theorem charge_bound (hd : Disjoint R Z) (v : V) :
    ((univ.filter fun x => v ∈ A.charge x).card : ℝ) ≤ (s : ℝ) ^ (0.055 : ℝ) := by
  by_cases hv : ∃ x, v ∈ A.charge x
  · obtain ⟨x, hx⟩ := hv
    obtain ⟨y, hy, hblock, _⟩ := A.mem_charge hx
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (A.descendant_bound (A.cells.part y) y hy)
    intro z hz
    obtain ⟨u, _, hu, hzu⟩ := A.mem_charge (mem_filter.mp hz).2
    rw [L.block_unique hd hblock hu]
    exact hzu
  · have he : (univ.filter fun x => v ∈ A.charge x) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hv ⟨x, (mem_filter.mp hx).2⟩
    rw [he, card_empty, Nat.cast_zero]
    positivity

theorem cost_bound (hd : Disjoint R Z) {i : I}
    (hb : ((B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) :
    ∑ x, A.cost i x ≤ (s : ℝ) ^ (20.055 : ℝ) := by
  have hh := sum_inter _ (B i) (A.charge_bound hd)
  simp_rw [inter_comm (B i)] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add' (by positivity) (by norm_num),
    show (20 : ℝ) + 0.055 = 20.055 by norm_num]

end Links.Division

end Chvatal.Cells
