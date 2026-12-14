import Chvatal.Strands.Area

/-!
# Extending the singletons

Replace each isolated vertex of A by an edge to its own fresh neighbor
in W. All other components of the short cover stay unchanged.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {A W U : Set V} {tests : Set (Set V)} {l q : ℕ}

def singles (H : SimpleGraph V) (A : Set V) := {x | x ∈ A ∧ H.neighborSet x = ∅}

lemma singles_sub : singles H A ⊆ tips H A := by
  rintro x ⟨hx, h⟩
  exact ⟨hx, by rw [h, Set.ncard_empty]; decide⟩

structure Extensions (G H : SimpleGraph V) (A W : Set V) where
  mate : singles H A ↪ V
  targets : ∀ i, mate i ∈ W
  adj : ∀ i, G.Adj i.val (mate i)
  disjoint : Disjoint A W

namespace Extensions

variable (D : Extensions G H A W) {i j : singles H A} {x : V}

def pair (i : singles H A) : Set V := {i.val, D.mate i}

def link (i : singles H A) := edge i.val (D.mate i)

def used := A ∪ Set.range D.mate

lemma mate_out (i) : D.mate i ∉ A :=
  fun h ↦ Set.disjoint_left.mp D.disjoint h (D.targets i)

lemma separate : Pairwise fun i j ↦ Disjoint (D.pair i) (D.pair j) := by
  intro i j hn
  refine Set.disjoint_left.mpr ?_
  rintro x (rfl | rfl) h
  · rcases h with he | he
    · exact hn (Subtype.ext he)
    · exact D.mate_out j ((show i.val = D.mate j from he) ▸ i.property.1)
  · rcases h with he | he
    · exact D.mate_out i ((show D.mate i = j.val from he).symm ▸ j.property.1)
    · exact hn (D.mate.injective he)

lemma contained (i) : D.pair i ⊆ D.used := by
  rintro x (rfl | rfl)
  · exact .inl i.property.1
  · exact .inr ⟨i, rfl⟩

lemma one (hx : x ∈ D.pair i) : ((D.link i).neighborSet x).ncard = 1 := by
  unfold link
  rw [edge_degree (D.adj i).ne]
  rcases hx with rfl | rfl
  · rw [hit_self, hit_zero (D.adj i).ne]
  · rw [hit_self, hit_zero (D.adj i).ne.symm]

lemma follows (i) (u v) (e : (D.link i).Adj u v) : v ∈ D.pair i :=
  (((edge_adj ..).mp e).1).elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2)

lemma valid (hs : ∀ x y, H.Adj x y → x ∈ A) :
    ConstantAlong (localGraph H D.pair D.link) := by
  refine agrees D.separate ?_ (fun i u _ v ↦ D.follows i u v)
  rintro i x (rfl | rfl) v e
  · have hm : v ∈ H.neighborSet i.val := e
    rw [i.property.2] at hm
    contradiction
  · exact (D.mate_out i (hs _ _ e)).elim

noncomputable def graph (hs : ∀ x y, H.Adj x y → x ∈ A) := (D.valid hs).paste

variable (hs : ∀ x y, H.Adj x y → x ∈ A)

lemma on_pair (hx : x ∈ D.pair i) :
    (D.graph hs).neighborSet x = (D.link i).neighborSet x := by
  rw [graph, ConstantAlong.neighbors, equal_at D.separate hx]

lemma elsewhere (hx : ¬∃ i, x ∈ D.pair i) :
    (D.graph hs).neighborSet x = H.neighborSet x := by
  rw [graph, ConstantAlong.neighbors, outside hx]

lemma acyclic (ha : H.IsAcyclic) : (D.graph hs).IsAcyclic := by
  apply (D.valid hs).acyclic
  intro a
  by_cases hm : ∃ i, a ∈ D.pair i
  · obtain ⟨i, hi⟩ := hm
    rw [equal_at D.separate hi, link]
    have hn : ¬ (⊥ : SimpleGraph V).Reachable i.val (D.mate i) :=
      mt reachable_bot.mp (D.adj i).ne
    simpa using isAcyclic_bot.sup_edge_of_not_reachable hn
  rw [outside hm]
  exact ha

lemma sub (h : H ≤ G) : D.graph hs ≤ G := by
  apply (D.valid hs).sub
  intro a
  by_cases hm : ∃ i, a ∈ D.pair i
  · obtain ⟨i, hi⟩ := hm
    rw [equal_at D.separate hi]
    exact (edge_le_iff G).mpr (.inr (D.adj i))
  rw [outside hm]
  exact h

end Extensions

end Chvatal.Strands
