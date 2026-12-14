import Chvatal.Outside
import Chvatal.Groups.Stages

/-!
# Neighbor lists at one stage

The outside ends of the edge assignment supply the lists. The copies
of a repeated outside end in distinct lists are counted separately.
-/

namespace Chvatal.Groups

open SimpleGraph Outside Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {T r M : ℕ}

def Eligible (G : SimpleGraph V) (r : ℕ) (D : Set V) :=
  D.ncard = r ∧ G.IsIndepSet D

def Expansion (G : SimpleGraph V) (T : ℕ) :=
  ∀ D, G.IsIndepSet D → 100 * T * D.ncard ≤ (neighbors G D).ncard

lemma pieces_independent {I : Type*} {U C : I → Set V} {Y : Set V}
    (hu : ∀ i, G.IsIndepSet (U i)) (hp : Pieces G U C Y) : G.IsIndepSet Y := by
  induction hp with
  | empty => exact G.isIndepSet_iff.mpr (by simp)
  | @add A B i _ hs _ hn ih =>
    apply G.isIndepSet_iff.mpr
    intro x hx y hy hne h
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact G.isIndepSet_iff.mp ih hx hy hne h
    · exact Set.disjoint_left.mp hn ⟨x,hx,h⟩ hy
    · exact Set.disjoint_left.mp hn ⟨y,hy,h.symm⟩ hx
    · exact G.isIndepSet_iff.mp (hu i) (hs hx).1 (hs hy).1 hne h

variable [Finite V]

omit [Finite V] in
lemma data (ht : 0 < T) (he : Expansion G T)
    (H : Finset (Set V)) (hh : ∀ D ∈ H, Eligible G r D) :
    Data G (fun a : H ↦ a.val) (fun _ ↦ ∅) (fun _ ↦ T*r) (100*T) T := by
  refine ⟨by exact_mod_cast ht, by omega, by simp, ?_, ?_, ?_⟩
  · intro a
    rw [(hh _ a.property).1]
    simp
  · simp
  · intro Y hY
    have hh' := he Y (pieces_independent (fun i ↦ (hh _ i.property).2) hY)
    have hs : neighbors G Y \ Y = neighbors G Y := by
      refine Set.Subset.antisymm Set.sdiff_subset (fun x hx ↦ ⟨hx,?_⟩)
      obtain ⟨y,hy,hyx⟩ := hx
      intro hx
      have hi := pieces_independent (fun i ↦ (hh _ i.property).2) hY
      exact G.isIndepSet_iff.mp hi hy hx hyx.ne hyx
    rw [hs]
    exact_mod_cast hh'

theorem one_stage (ht : 0 < T) (he : Expansion G T)
    (H : Finset (Set V)) (hh : ∀ D ∈ H, Eligible G r D)
    (hm : ∀ v, #{D ∈ H | v ∈ D} ≤ M) :
    ∃ R : Set V → Set V, (∀ D ∈ H, (R D).ncard = T*r ∧ R D ⊆ neighbors G D) ∧
      ∀ v, #{D ∈ H | v ∈ R D} ≤ 100*T*M := by
  have hm' : ∀ v, {a : H | v ∈ a.val}.ncard ≤ M := by
    intro v
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    have hs : Subtype.val '' {a : H | v ∈ a.val} ⊆ (↑{D ∈ H | v ∈ D} : Set (Set V)) := by
      rintro D ⟨a,ha,rfl⟩
      exact mem_filter.mpr ⟨a.property,ha⟩
    exact (Set.ncard_le_ncard hs).trans (by rw [Set.ncard_coe_finset]; exact hm v)
  obtain ⟨A⟩ := Outside.assign (data ht he H hh) hm'
  let R (D : Set V) := if h : D ∈ H then
      Set.range (fun j : Fin (T*r) ↦ A.outside ⟨⟨D,h⟩,j⟩) else ∅
  refine ⟨R,?_,?_⟩
  · intro D hD
    simp only [R,dite_eq_left hD]
    constructor
    · rw [Set.ncard_range_of_injective (A.distinct ⟨D,hD⟩), Nat.card_fin]
    · rintro _ ⟨j,rfl⟩
      exact ⟨_,A.mem ⟨⟨D,hD⟩,j⟩,A.adj _⟩
  · intro v
    let B := {a | A.outside a = v}
    have hs : (↑{D ∈ H | v ∈ R D} : Set (Set V)) ⊆ (fun a ↦ a.fst.val) '' B := by
      intro D hD
      obtain ⟨hd,hv⟩ := mem_filter.mp hD
      simp only [R,dite_eq_left hd] at hv
      obtain ⟨j,hj⟩ := hv
      exact ⟨⟨⟨D,hd⟩,j⟩,hj,rfl⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans (A.total v))

theorem selector (ht : 0 < T) (he : Expansion G T) (K : ℝ) (hK : 0 ≤ K) :
    ∃ pick : ℕ → Finset (Set V) → Set V → Set V, ∀ r H,
      (∀ D ∈ H, Eligible G r D) →
      (∀ D ∈ H, ((pick r H D).ncard : ℝ) ≤ T * (r : ℝ)) ∧
      ((∀ v, (#{D ∈ H | v ∈ D} : ℝ) ≤ cap K r) →
        (∀ D ∈ H, (pick r H D).ncard = T*r ∧ pick r H D ⊆ neighbors G D) ∧
        ∀ v, (#{D ∈ H | v ∈ pick r H D} : ℝ) ≤ (100*T : ℝ) * cap K r) := by
  classical
  suffices ∀ r (H : Finset (Set V)), ∃ R : Set V → Set V,
      (∀ D ∈ H, Eligible G r D) →
      (∀ D ∈ H, ((R D).ncard : ℝ) ≤ T * (r : ℝ)) ∧
      ((∀ v, (#{D ∈ H | v ∈ D} : ℝ) ≤ cap K r) →
        (∀ D ∈ H, (R D).ncard = T*r ∧ R D ⊆ neighbors G D) ∧
        ∀ v, (#{D ∈ H | v ∈ R D} : ℝ) ≤ (100*T : ℝ) * cap K r) by
    choose pick hp using this
    exact ⟨pick,hp⟩
  intro r H
  by_cases hh : ∀ D ∈ H, Eligible G r D
  · by_cases hb : ∀ v, (#{D ∈ H | v ∈ D} : ℝ) ≤ cap K r
    · have hm (v : V) : #{D ∈ H | v ∈ D} ≤ ⌊cap K r⌋₊ := Nat.le_floor (hb v)
      obtain ⟨R,hr,hu⟩ := one_stage ht he H hh hm
      refine ⟨R,fun _ ↦ ⟨fun D hd ↦ ?_,fun _ ↦ ⟨hr,fun v ↦ ?_⟩⟩⟩
      · rw [(hr D hd).1, Nat.cast_mul]
      · have : (#{D ∈ H | v ∈ R D} : ℝ) ≤ (100*T : ℝ) * (⌊cap K r⌋₊ : ℝ) := by
          exact_mod_cast hu v
        exact this.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (cap_nonneg hK r)) (by positivity))
    · exact ⟨fun _ ↦ ∅,fun _ ↦ ⟨fun _ _ ↦ by simp; positivity,fun e ↦ (hb e).elim⟩⟩
  · exact ⟨fun _ ↦ ∅,fun e ↦ (hh e).elim⟩

end Chvatal.Groups
