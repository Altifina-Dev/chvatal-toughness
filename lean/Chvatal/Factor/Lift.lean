import Chvatal.Factor.Gadget

/-!
# Reading a regular factor from a gadget matching

For each copy at a vertex, take the edge whose incidence is matched to
that copy. The opposite incidence of that edge must also be matched to
a copy. Thus the selected edges agree at their two ends.
-/

namespace Chvatal.Factor

open SimpleGraph

/-- The matching-to-factor implication in Lemma 2.3. It works for every
degree, including zero, whenever the gadget has a perfect matching. -/
theorem exists_regular_of_matching {V : Type*} [Finite V] {G : SimpleGraph V} {f : ℕ}
    (h : ∃ M : (gadget G f).Subgraph, M.IsPerfectMatching) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f := by
  obtain ⟨M, hM⟩ := h
  have matched (x : V) (i : Fin f) : ∃ d : G.Dart, M.Adj (.inl (x, i)) (.inr d) := by
    obtain ⟨p | d, hp, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (.inl (x, i))
    · exact False.elim (M.adj_sub hp)
    · exact ⟨d, hp⟩
  choose dart hm using matched
  have hfst (x i) : x = (dart x i).fst := M.adj_sub (hm x i)
  have rev (x i) : ∃ j, dart (dart x i).snd j = (dart x i).symm := by
    obtain ⟨⟨y, j⟩ | e, he, _⟩ :=
      Subgraph.isPerfectMatching_iff.mp hM (.inr (dart x i).symm)
    · have hy : y = (dart x i).snd := M.adj_sub he
      subst y
      exact ⟨j, Sum.inr.inj (hM.1.eq_of_adj_left (hm _ j) he.symm)⟩
    · have hrev : (dart x i).symm.symm = e := M.adj_sub he
      rw [Dart.symm_symm] at hrev
      subst e
      cases hM.1.eq_of_adj_right (hm x i) he
  let next := fun x i => (dart x i).snd
  have ha (x i) : G.Adj x (next x i) := by
    exact (congrArg (fun y => G.Adj y (next x i)) (hfst x i)).mpr (dart x i).adj
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ i, next x i = y
    symm := by
      constructor
      rintro x _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := rev x i
      refine ⟨j, ?_⟩
      change (dart (dart x i).snd j).snd = x
      rw [hj]
      exact (hfst x i).symm
    loopless := by
      constructor
      rintro x ⟨i, hi⟩
      exact (ha x i).ne hi.symm }
  refine ⟨H, ?_, ?_⟩
  · rintro x _ ⟨i, rfl⟩
    exact ha x i
  · intro x
    have hi : Function.Injective (next x) := by
      intro i j hij
      have he : dart x i = dart x j :=
        Dart.ext _ _ (Prod.ext ((hfst x i).symm.trans (hfst x j)) hij)
      have hd := hm x i
      rw [he] at hd
      exact (Prod.mk.inj (Sum.inl.inj (hM.1.eq_of_adj_right hd (hm x j)))).2
    change (Set.range (next x)).ncard = f
    rw [Set.ncard_range_of_injective hi, Nat.card_fin]

end Chvatal.Factor
