import Chvatal.Modules.Last

/-!
# Maximal module and core families

Both choices are maximal disjoint packings. The uncovered sets
therefore inherit the independent-set estimates from the split
argument. For modules these estimates are per level, including
the final level where no patch can be taken.
-/

namespace Chvatal.Modules

open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V} {t m f b l : ℕ} {S X : Set V}
    {P : Set V → Prop} {D : Set (Set V)}

structure Packed (P : Set V → Prop) (S : Set V) (D : Set (Set V)) : Prop where
  good : ∀ U ∈ D, U ⊆ S ∧ U.Nonempty ∧ P U
  disjoint : D.PairwiseDisjoint id
  maximal : ∀ U ⊆ S \ ⋃₀ D, U.Nonempty → ¬ P U

theorem pack (P : Set V → Prop) (S : Set V) : ∃ D, Packed P S D := by
  let T : Set (Set (Set V)) := {D | (∀ U ∈ D, U ⊆ S ∧ U.Nonempty ∧ P U) ∧ D.PairwiseDisjoint id}
  have hn : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨D, ⟨hd, hj⟩, hmax⟩ := T.toFinite.exists_maximal hn
  refine ⟨D, hd, hj, ?_⟩
  intro U hu hne hp
  have hh : ∀ Y ∈ D, Disjoint U Y := by
    intro Y hy
    exact Set.disjoint_left.mpr fun _ hx hx' ↦ (hu hx).2 ⟨Y, hy, hx'⟩
  have hi : insert U D ∈ T := by
    constructor
    · intro Y hy
      rcases hy with rfl | hy
      · exact ⟨fun _ h ↦ (hu h).1, hne, hp⟩
      · exact hd Y hy
    · intro Y hy Z hz he
      rcases hy with rfl | hy <;> rcases hz with rfl | hz
      · exact (he rfl).elim
      · exact hh _ hz
      · exact (hh _ hy).symm
      · exact hj hy hz he
  have hU : U ∈ D := hmax hi (Set.subset_insert _ _) (Set.mem_insert _ _)
  obtain ⟨x, hx⟩ := hne
  exact Set.disjoint_left.mp (hh U hU) hx hx

def Core (G : SimpleGraph V) (m t : ℕ) (X : Set V) :=
  m ≤ X.ncard ∧ Tough (G.induce X) t

def ModuleSet (G : SimpleGraph V) (A : Levels V) (l m t : ℕ) (X : Set V) :=
  Core G m t X ∧ Power (G.induce X) (3/4) 1 ∧
    ∃ i, 1 ≤ i ∧ i ≤ l ∧ ∀ x ∈ X, A.level x = i

lemma Packed.core_bound (h : Packed (Core G m t) S D) (hm : 0 < m)
    (hx : X ⊆ S \ ⋃₀ D) : HasIndependent G X (m + 2*t) := by
  apply core_remainder
  intro Y hy hY ht
  exact h.maximal Y (hy.trans hx) ((Set.ncard_pos (s := Y)).mp (hm.trans_le hY)) ⟨hY, ht⟩

omit [Finite V] in
lemma HasIndependent.mono {a a' : ℕ} (h : HasIndependent G X a) (ha : a ≤ a') :
    HasIndependent G X a' := by
  obtain ⟨I, hi, hI, hc⟩ := h
  exact ⟨I, hi, hI, hc.trans (Nat.mul_le_mul_right _ ha)⟩

lemma Packed.core_nonempty (h : Packed (Core G m t) S D) (hm : 0 < m)
    {r : ℕ} (ht : Tough G r) (ho : 2*r+1 ≤ Nat.card V) (hs : Nat.card V ≤ 2*S.ncard)
    (hr : 2 * (m + 2*t) < r) : D.Nonempty := by
  by_contra hn
  have he : S ⊆ S \ ⋃₀ D := by simp [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨I, -, hi, hc⟩ := h.core_bound hm he
  have hh := (ht.independent_expansion ho hi).trans (Set.ncard_le_card _)
  have hc' : 0 < I.ncard := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h', Nat.mul_zero] at hc
    omega
  have hlt := Nat.mul_lt_mul_of_pos_right hr hc'
  rw [Nat.mul_assoc] at hlt
  exact hlt.not_ge (hh.trans (hs.trans (Nat.mul_le_mul_left 2 hc)))

def moduleBound (m t f : ℕ) := max (17 * max m (16^4) + 4*t) (2*f)

section

variable [Fintype V] [DecidableEq V] {A : Levels V} {H : ℕ → ℕ}

lemma Packed.module_bound (h : Packed (ModuleSet G A l m t) S D) (hm : 0 < m)
    (hf : 0 < f) (hb : 4*b ≤ f) (hc : A.Closed G H b f l)
    (hn : Nat.card V ≤ H l) (hx : X ⊆ S \ ⋃₀ D)
    {i : ℕ} (hi : 1 ≤ i) (hlevel : ∀ x ∈ X, A.level x = i) :
    HasIndependent G X (moduleBound m t f) := by
  by_cases hl : i ≤ l
  · apply HasIndependent.mono _ (le_max_left _ _)
    apply module_remainder
    intro Y hy hY hh
    exact h.maximal Y (hy.trans hx) ((Set.ncard_pos (s := Y)).mp (hm.trans_le hY))
      ⟨⟨hY, hh.1⟩, hh.2, i, hi, hl, fun x hx ↦ hlevel x (hy hx)⟩
  · exact (last_level hc hn hf hb (fun x hx ↦ by rw [hlevel x hx]; omega)).mono
      (le_max_right _ _)

end

end

end Chvatal.Modules
