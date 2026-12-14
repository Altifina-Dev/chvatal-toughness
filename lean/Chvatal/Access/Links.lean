import Chvatal.Access.Groups

/-!
# Connectivity witnessed by exit paths
-/

namespace Chvatal.Access

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {X E : Set V}
    {U : I → Set V} {Q : Set (SwitchPath G)}

def links (U : I → Set V) (Q : Set (SwitchPath G)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ p ∈ Q, ∃ x ∈ U i, ∃ y ∈ U j, x ∈ p.ends ∧ y ∈ p.ends
  symm := ⟨by
    rintro i j ⟨hne, p, hp, x, hx, y, hy, hx', hy'⟩
    exact ⟨hne.symm, p, hp, y, hy, x, hx, hy', hx'⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma Joins.links_connected [Nonempty I] [Finite V] (hj : Joins U Q) (h : Groups X U) :
    (links U Q).Connected := by
  classical
  obtain ⟨f, hf, _⟩ := h.representatives
  refine ⟨fun i j ↦ ?_⟩
  let c (x : V) := decide (∃ a, x ∈ U a ∧ (links U Q).Reachable i a)
  have he (a) (x) (hx : x ∈ U a) : c x = true ↔ (links U Q).Reachable i a := by
    unfold c
    rw [decide_eq_true_iff]
    exact ⟨by rintro ⟨b, hb, hr⟩; exact h.unique hb hx ▸ hr, fun hr ↦ ⟨a, hx, hr⟩⟩
  have hc : ∀ a, Flat c (U a) := by
    intro a x hx y hy
    exact Bool.eq_iff_iff.mpr ((he a x hx).trans (he a y hy).symm)
  have ha : Agrees Q c := by
    intro p hp x hx y hy
    obtain ⟨a, hxa⟩ := hj.ends ⟨p, hp, hx⟩
    obtain ⟨b, hyb⟩ := hj.ends ⟨p, hp, hy⟩
    have hr : (links U Q).Reachable a b := by
      by_cases hn : a = b
      · exact hn ▸ Reachable.rfl
      exact Adj.reachable (show (links U Q).Adj a b from ⟨hn, p, hp, x, hxa, y, hyb, hx, hy⟩)
    apply Bool.eq_iff_iff.mpr
    rw [he a _ hxa, he b _ hyb]
    exact ⟨fun h ↦ h.trans hr, fun h ↦ h.trans hr.symm⟩
  have hi := (he i _ (hf i)).mpr Reachable.rfl
  have eq := hj.connected c hc ha (f i) ⟨i, hf i⟩ (f j) ⟨j, hf j⟩
  exact (he j _ (hf j)).mp (eq.symm.trans hi)

/-- The graph on switches may retain only a spanning tree of the links. -/
structure ExitPaths (W : I → CycleSwitch G) (E : Set V) where
  paths : Set (SwitchPath G)
  bundle : Bundle (ExitLists.allExits W) E paths
  all : pairedEnds paths = ExitLists.allExits W
  tree : SimpleGraph I
  isTree : tree.IsTree
  witness : ∀ i j, tree.Adj i j → ∃ p ∈ paths, ∃ x ∈ (W i).exits,
    ∃ y ∈ (W j).exits, x ∈ p.ends ∧ y ∈ p.ends

lemma groups_exits (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices) :
    Groups (ExitLists.allExits W) (fun i ↦ (W i).exits) := by
  refine ⟨fun i x hx ↦ ⟨i, hx⟩, fun i j hn ↦ ?_, fun i ↦ (W i).exits_ncard.ge⟩
  exact (disj hn).mono (W i).exits_subset (W j).exits_subset

lemma even_exits [Finite V] [Finite I] (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (even : Even (Nat.card I)) : Even (ExitLists.allExits W).ncard := by
  classical
  let := Fintype.ofFinite I
  have he : ExitLists.allExits W = ⋃ i, (W i).exits := by ext; simp [ExitLists.allExits]
  rw [he, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) (groups_exits W disj).apart,
    finsum_eq_sum_of_fintype]
  simp only [CycleSwitch.exits_ncard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card] at even
  exact even.mul_right _

end Chvatal.Access
