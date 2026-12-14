import Chvatal.Access.Labels

/-!
# A spanning tree on the labels

Select a spanning tree of the graph given by the paths. Each tree edge
is assigned its own path, indexed by the unordered pair of labels. On
any one original tree the paths for distinct edges have disjoint vertices.
-/

namespace Chvatal.Access.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} (T : LabelTrees G X A)
    {Q : Fin 400 → Set (SwitchPath G)}

def links (Q : Fin 400 → Set (SwitchPath G)) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ i, ∃ p ∈ Q i, T.leaf i a ∈ p.ends ∧ T.leaf i b ∈ p.ends
  symm := ⟨by
    rintro a b ⟨hn, i, p, hp, ha, hb⟩
    exact ⟨hn.symm, i, p, hp, hb, ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma links_connected [Nonempty A] (h : T.Connects Q) : (T.links Q).Connected := by
  classical
  refine ⟨fun a b ↦ ?_⟩
  let c (u) := decide ((T.links Q).Reachable a u)
  let d (i : Fin 400) (x : V) := decide (∃ u, T.leaf i u = x ∧ c u = true)
  have leaf (i u) : d i (T.leaf i u) = c u := by
    apply Bool.eq_iff_iff.mpr
    simp [d, (T.leaf i).injective.eq_iff]
  have agree (i) : Agrees (Q i) (d i) := by
    intro p hp x hx y hy
    obtain ⟨u, rfl⟩ := h.ends i ⟨p, hp, hx⟩
    obtain ⟨v, rfl⟩ := h.ends i ⟨p, hp, hy⟩
    rw [leaf, leaf]
    have hr : (T.links Q).Reachable u v := by
      by_cases hn : u = v
      · exact hn ▸ Reachable.rfl
      · exact Adj.reachable ⟨hn, i, p, hp, hx, hy⟩
    apply Bool.eq_iff_iff.mpr
    simp only [c, decide_eq_true_iff]
    exact ⟨fun e ↦ e.trans hr, fun e ↦ e.trans hr.symm⟩
  have he : c b = true := (h.connected d c leaf agree b a).trans
    (decide_eq_true Reachable.rfl)
  exact of_decide_eq_true he

structure Spanning where
  tree : SimpleGraph A
  isTree : tree.IsTree
  index : tree.edgeSet → Fin 400
  path : tree.edgeSet → SwitchPath G
  inside : ∀ e, (path e).graph ≤ (T.tree (index e)).graph
  ends : ∀ e, (path e).ends = T.leaf (index e) '' (e.val : Set A)
  disjoint : ∀ e f, e ≠ f → index e = index f → Disjoint (path e).vertices (path f).vertices

lemma realize {H : SimpleGraph A} (sub : H ≤ T.links Q) (e : H.edgeSet) :
    ∃ i, ∃ p ∈ Q i, p.ends = T.leaf i '' (e.val : Set A) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hne, i, p, hp, ha, hb⟩ := sub (show H.Adj a b from he)
    have heq : p.ends = {T.leaf i a, T.leaf i b} := by
      symm
      refine Set.eq_of_subset_of_ncard_le (Set.insert_subset ha
        (Set.singleton_subset_iff.mpr hb)) ?_ ?_
      · change ({p.src, p.dst} : Set V).ncard ≤ _
        rw [Set.ncard_pair p.ne, Set.ncard_pair ((T.leaf i).injective.ne hne)]
      · change ({p.src, p.dst} : Set V).Finite
        simp
    refine ⟨i, p, hp, ?_⟩
    change p.ends = T.leaf i '' (s(a, b) : Set A)
    rw [Sym2.coe_mk, Set.image_pair, heq]

theorem spanning [Finite V] [Finite A] [Nontrivial A] : Nonempty T.Spanning := by
  obtain ⟨Q, hQ⟩ := T.connected_paths
  obtain ⟨H, sub, hH⟩ := (T.links_connected hQ).exists_isTree_le
  choose i p hp he using T.realize sub
  refine ⟨H, hH, i, p, fun e ↦ hQ.inside _ _ (hp e), he, ?_⟩
  intro e f hn eq
  have hne : p e ≠ p f := by
    intro hh
    have hu := he e
    rw [eq, hh, he f] at hu
    have eq' := Set.image_injective.mpr (T.leaf (i f)).injective hu
    exact hn (Subtype.ext (Sym2.ext fun x ↦ Set.ext_iff.mp eq'.symm x))
  exact (hQ.bundle (i f)).disjoint (eq ▸ hp e) (hp f) hne

end Chvatal.Access.LabelTrees
