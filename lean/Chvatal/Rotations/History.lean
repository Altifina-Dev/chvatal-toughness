import Chvatal.Rotations.Collision
import Chvatal.Rotations.Size
import Chvatal.Toughness

/-!
# Earlier positions in a witness

Only the set of earlier positions matters for exclusions and for the
common-visit condition. A visit to the same interval on several occasions
is counted once. Paths with different histories may share a position.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

structure Level (V W : Type*) where
  bin : V → Finset W
  weight : W → ℝ
  past : W → Set V
  nonneg : ∀ i, 0 ≤ weight i

namespace Level

variable {V W P : Type*} (L : Level V W)

noncomputable def mass (v : V) := ∑ i ∈ L.bin v, L.weight i

noncomputable def total [Fintype V] := ∑ v, L.mass v

noncomputable def hit (U : Set V) (i : W) :=
  if (L.past i ∩ U).Nonempty then L.weight i else 0

noncomputable def trail (U : Set V) (v : V) := ∑ i ∈ L.bin v, L.hit U i

noncomputable def present (U : Set V) (v : V) := if v ∈ U then L.mass v else 0

noncomputable def including (U : Set V) (v : V) :=
  ∑ i ∈ L.bin v, if (insert v (L.past i) ∩ U).Nonempty then L.weight i else 0

lemma mass_nonneg (v : V) : 0 ≤ L.mass v := sum_nonneg fun i _ ↦ L.nonneg i

lemma total_nonneg [Fintype V] : 0 ≤ L.total := sum_nonneg fun v _ ↦ L.mass_nonneg v

lemma hit_nonneg (U : Set V) (i : W) : 0 ≤ L.hit U i := by
  unfold hit
  split
  · exact L.nonneg i
  · exact le_rfl

lemma trail_nonneg (U : Set V) (v : V) : 0 ≤ L.trail U v :=
  sum_nonneg fun i _ ↦ L.hit_nonneg U i

lemma including_nonneg (U : Set V) (v : V) : 0 ≤ L.including U v := by
  refine sum_nonneg fun i _ ↦ ?_
  split
  · exact L.nonneg i
  · exact le_rfl

lemma including_le (U : Set V) (v : V) : L.including U v ≤ (L.trail U + L.present U) v := by
  by_cases hv : v ∈ U
  · have he : L.including U v = L.mass v := by
      exact sum_congr rfl fun i _ ↦ ite_eq_left ⟨v,Set.mem_insert _ _,hv⟩
    simp only [he,Pi.add_apply,present,ite_eq_left hv]
    exact le_add_of_nonneg_left (L.trail_nonneg U v)
  · simp only [Pi.add_apply,present,ite_eq_right hv,add_zero]
    apply sum_le_sum
    intro i _
    unfold hit
    split
    · rename_i h
      obtain ⟨x,hx,hx'⟩ := h
      have hh : (L.past i ∩ U).Nonempty :=
        ⟨x,hx.resolve_left (fun e ↦ hv (e ▸ hx')),hx'⟩
      rw [ite_eq_left hh]
    · exact L.hit_nonneg U i

def Close (J : Finset (P × P)) (block : V → P) (U T : Set V) (x y : V) :=
  (∃ u ∈ U, ∃ v ∈ T, (block u,block v) ∈ J) ∨
  (∃ u ∈ U, (block u,block y) ∈ J) ∨ (∃ v ∈ T, (block x,block v) ∈ J)

noncomputable def visits (block : V → P) (i : W) (p : P) := L.hit (block ⁻¹' {p}) i

noncomputable def history (block : V → P) (v : V) (p : P) :=
  L.trail (block ⁻¹' {p}) v

lemma visits_eq (block : V → P) (i : W) {v : V} (hv : v ∈ L.past i) :
    L.visits block i (block v) = L.weight i := ite_eq_left ⟨v,hv,rfl⟩

lemma close_meet {J : Finset (P × P)} {block : V → P} {i j : W} {x y : V}
    (h : Close J block (L.past i) (L.past j) x y) :
    Meet J (L.visits block i) (L.visits block j) (block x) (block y)
      (L.weight i) (L.weight j) := by
  rcases h with ⟨u,hu,v,hv,he⟩|⟨u,hu,he⟩|⟨v,hv,he⟩
  · exact .inl ⟨_,_,he,(L.visits_eq _ _ hu).ge,(L.visits_eq _ _ hv).ge⟩
  · exact .inr (.inl ⟨_,he,(L.visits_eq _ _ hu).ge⟩)
  · exact .inr (.inr ⟨_,he,(L.visits_eq _ _ hv).ge⟩)

variable [Fintype P] [DecidableEq P]

def Frequent (block : V → P) (τ : ℝ) (x : V) :=
  τ ≤ L.mass x ∧ energy (L.history block x) ≤ (L.mass x/100)^2

theorem independent {J : Finset (P × P)} {G : SimpleGraph V} {block : V → P}
    {τ : ℝ} (hτ : 0 < τ) (hn : Neighbors J)
    (hc : ∀ x y, G.Adj x y → ∀ i ∈ L.bin x, ∀ j ∈ L.bin y,
      Close J block (L.past i) (L.past j) x y) :
    G.IsIndepSet {v | L.Frequent block τ v} := by
  apply G.isIndepSet_iff.mpr
  intro x hx y hy _ e
  obtain ⟨i,hi,j,hj,hij⟩ := separated_pair (S := L.bin x) (T := L.bin y)
    (u := L.weight) (v := L.weight) (X := L.visits block) (Y := L.visits block)
    hn (fun i _ ↦ L.nonneg i) (fun j _ ↦ L.nonneg j)
    (fun i _ p ↦ L.hit_nonneg _ i) (fun j _ p ↦ L.hit_nonneg _ j)
    (hτ.trans_le hx.1) (hτ.trans_le hy.1) hx.2 hy.2 (block x) (block y)
  exact hij (L.close_meet (hc x y e i hi j hj))

end Level
end Chvatal.Rotations
