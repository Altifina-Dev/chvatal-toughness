import Chvatal.Strands.Isolated
import Chvatal.Strands.Together

/-!
# The original nontrivial strands

Extending a singleton gives two ends in place of its two old incidences.
The added end is at distance one in the chosen auxiliary graph.
-/

namespace Chvatal.Strands.Extensions

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {A W : Set V} {tests : Set (Set V)} {l q : ℕ}
    (D : Extensions G H A W) (h : ShortCover G A tests l q H)
    {i : singles H A} {x y : V}

lemma on_link (hx : x ∈ D.pair i) (hr : (D.link i).Reachable x y) : y ∈ D.pair i := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ e _ => exact D.follows i _ _ e

lemma in_old (hx : x ∈ D.used) (hn : ¬∃ i, x ∈ D.pair i) : x ∈ A :=
  hx.resolve_right (fun ⟨i, he⟩ ↦ hn ⟨i, .inr he.symm⟩)

lemma original [Finite V] : Original G D.used (D.graph h.support) := by
  refine ⟨D.sub h.support h.sub, ?_, D.acyclic h.support h.acyclic, ?_, ?_⟩
  · intro a b he
    by_cases hm : ∃ i, a ∈ D.pair i
    · obtain ⟨i, hi⟩ := hm
      exact D.contained i hi
    change b ∈ (D.graph h.support).neighborSet a at he
    rw [D.elsewhere h.support hm] at he
    exact .inl (h.support _ _ he)
  · intro a
    by_cases hm : ∃ i, a ∈ D.pair i
    · obtain ⟨i, hi⟩ := hm
      rw [D.on_pair h.support hi, D.one hi]
      decide
    rw [D.elsewhere h.support hm]
    exact h.degree _
  · intro a ha
    by_cases hm : ∃ i, a ∈ D.pair i
    · obtain ⟨i, hi⟩ := hm
      rw [D.on_pair h.support hi, ← Set.ncard_pos (Set.toFinite _), D.one hi]
      decide
    rw [D.elsewhere h.support hm]
    by_contra hn
    let i : singles H A := ⟨a, D.in_old ha hm, Set.not_nonempty_iff_eq_empty.mp hn⟩
    exact hm ⟨i, .inl rfl⟩

lemma size [Finite V] (hl : 1 ≤ l) (hx : x ∈ D.used) :
    {y | (D.graph h.support).Reachable x y}.ncard ≤ l+1 := by
  by_cases hm : ∃ i, x ∈ D.pair i
  · obtain ⟨i, hi⟩ := hm
    have sub : {y | (D.graph h.support).Reachable x y} ⊆ D.pair i := by
      intro y hy
      have hr := ((D.valid h.support).reach hy).2
      rw [equal_at D.separate hi] at hr
      exact D.on_link hi hr
    refine (Set.ncard_le_ncard sub).trans ?_
    rw [pair, Set.ncard_pair (D.adj i).ne]
    omega
  refine le_trans (Set.ncard_le_ncard ?_) (h.size x (D.in_old hx hm))
  intro y hy
  have hr := ((D.valid h.support).reach hy).2
  rw [outside hm] at hr
  exact hr

lemma tips_eq : tips (D.graph h.support) D.used = tips H A ∪ Set.range D.mate := by
  ext x
  by_cases hm : ∃ i, x ∈ D.pair i
  · obtain ⟨i, hi⟩ := hm
    have ht : x ∈ tips (D.graph h.support) D.used :=
      ⟨D.contained i hi, by rw [D.on_pair h.support hi, D.one hi]⟩
    refine iff_of_true ht ?_
    rcases hi with rfl | rfl
    · exact .inl (singles_sub i.property)
    · exact .inr ⟨i, rfl⟩
  have hn : x ∉ Set.range D.mate := fun ⟨i, he⟩ ↦ hm ⟨i, .inr he.symm⟩
  change (x ∈ A ∪ Set.range D.mate ∧ ((D.graph h.support).neighborSet x).ncard ≤ 1) ↔
    (x ∈ A ∧ (H.neighborSet x).ncard ≤ 1) ∨ x ∈ Set.range D.mate
  rw [Set.mem_union, or_iff_left hn, or_iff_left hn, D.elsewhere h.support hm]

end Chvatal.Strands.Extensions
