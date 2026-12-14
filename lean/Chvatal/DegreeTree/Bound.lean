import Chvatal.DegreeTree.Marks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

/-!
# The degree constraint on a labeled graph

Minimize total excess over connected edge sets, breaking ties by size.
The minimizer is a tree. Initially mark all vertices above their bounds.
The exchange argument then supplies a set of marks whose removal has
the same effect in the tree and the whole graph. Counting the edges
lost from the tree contradicts the assumed component bound.
-/

namespace Chvatal.Conflict.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (L : Multigraph V E)

def Spans (A : Finset E) : Prop := ∀ x y, L.Linked A x y

variable [Fintype V]

noncomputable def excess (g : V → ℕ) (A : Finset E) : ℕ :=
  ∑ v, (L.deg A v - g v)

/-- While improving the tree, no degree may exceed both the original
degree and the desired bound. -/
noncomputable def cap (g : V → ℕ) (T : Finset E) (v : V) :=
  max (L.deg T v) (g v)

noncomputable def overloaded (g : V → ℕ) (T : Finset E) :=
  univ.filter (fun v ↦ g v < L.deg T v)

variable [DecidableEq E]

structure Optimal (g : V → ℕ) (T : Finset E) : Prop where
  spans : L.Spans T
  forest : L.IsForest T
  minimal : ∀ A, L.Spans A → L.excess g T ≤ L.excess g A

variable {L} {g : V → ℕ} {S : Finset V} {T A B : Finset E}

omit [Fintype V] [DecidableEq E] in
lemma Choice.spans {d : V → ℕ} (h : L.Choice d T S A) (ht : L.Spans T) :
    L.Spans A :=
  fun x y ↦ (h.all_conn x y).mpr (ht x y)

omit [Fintype V] in
/-- No connectivity is lost on deleting an edge whose ends remain linked. -/
lemma Spans.erase {e : E} (ht : L.Spans T)
    (h : L.Linked (T.erase e) (L.src e) (L.dst e)) : L.Spans (T.erase e) := by
  intro u v
  apply (ht u v).lift
  intro f hf
  by_cases he : f = e
  · subst f
    exact h
  · exact .edge (mem_erase.mpr ⟨he, hf⟩)

lemma exists_optimal (h : L.Spans A) (g : V → ℕ) : ∃ T, L.Optimal g T := by
  let P (n : ℕ) := ∃ T, L.Spans T ∧ L.excess g T = n
  have hex : ∃ n, P n := ⟨_, A, h, rfl⟩
  let Q (n : ℕ) := ∃ T, L.Spans T ∧ L.excess g T ≤ Nat.find hex ∧ T.card = n
  have hsize : ∃ n, Q n := by
    obtain ⟨T, ht, he⟩ := Nat.find_spec hex
    exact ⟨_, T, ht, he.le, rfl⟩
  obtain ⟨T, ht, he, hc⟩ := Nat.find_spec hsize
  refine ⟨T, ht, ?_, fun B hb ↦ he.trans (Nat.find_min' hex ⟨B, hb, rfl⟩)⟩
  intro e heT hl
  have he' : L.excess g (T.erase e) ≤ L.excess g T :=
    sum_le_sum (fun v _ ↦ Nat.sub_le_sub_right (L.deg_mono (erase_subset _ _) v) _)
  have hlo : Nat.find hsize ≤ (T.erase e).card :=
    Nat.find_min' hsize ⟨_, ht.erase hl, he'.trans he, rfl⟩
  exact (card_erase_lt_of_mem heT).not_ge (hc.le.trans hlo)

lemma Optimal.forced (ht : L.Optimal g T) (ha : L.Spans A)
    (hb : ∀ v, L.deg A v ≤ L.cap g T v)
    {z} (hz : z ∈ L.overloaded g T) : L.deg T z ≤ L.deg A z := by
  by_contra hn
  apply (ht.minimal A ha).not_gt
  unfold excess
  refine sum_lt_sum ?_ ⟨z, mem_univ _, ?_⟩
  · intro v _
    have hv := hb v
    unfold cap at hv
    omega
  · have := (mem_filter.mp hz).2
    omega

lemma Optimal.initial (ht : L.Optimal g T) :
    L.Stable (L.cap g T) T (L.overloaded g T) := by
  intro A ha e he hs
  apply (ha.conn _ _).mp
  by_contra hn
  have hr := empty_subset (L.overloaded g T)
  have hlink := ha.spans ht.spans (L.src e) (L.dst e)
  rw [← L.away_empty A] at hlink
  obtain ⟨B, z, hz, _, hb, hlt⟩ := (ha.relax hr).replace hr he hs hlink hn
  exact hlt.not_ge ((ha.degree_eq hz).le.trans
    (ht.forced (hb.spans ht.spans) hb.bound hz))

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma IsForest.subset (ht : L.IsForest T) (h : A ⊆ T) : L.IsForest A :=
  fun _ he hl ↦ ht _ (h he) (hl.mono (erase_subset_erase _ h))

/-- The subforest on a vertex set S has at most |S| edges. It suffices
to count vertices outside S as distinct components. -/
lemma IsForest.card_le (ht : L.IsForest A)
    (hs : ∀ e ∈ A, L.src e ∈ S ∧ L.dst e ∈ S) : A.card ≤ S.card := by
  let f : ↥(Sᶜ : Finset V) → L.Components A := fun v ↦ L.comp A v
  have hi : Function.Injective f := by
    intro x y heq
    have hh : L.Linked A x y := L.comp_eq.mp heq
    have hx := mem_compl.mp x.property
    have hh' := hh.map_eq (fun v ↦ v = x.val) (by
      intro e he
      have h₁ : L.src e ≠ x.val := fun h ↦ hx (h ▸ (hs e he).1)
      have h₂ : L.dst e ≠ x.val := fun h ↦ hx (h ▸ (hs e he).2)
      simp [h₁, h₂])
    exact Subtype.ext (Eq.symm (Eq.mp hh' rfl))
  have hc : Fintype.card ↥(Sᶜ : Finset V) ≤ L.count A :=
    Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe, card_compl] at hc
  have := L.forest_card ht
  omega

/-- Summing the degrees on S counts each lost edge once, plus one more
for each edge internal to S. -/
lemma IsForest.deg_sum (ht : L.IsForest T) (S : Finset V) :
    (∑ v ∈ S, L.deg T v) ≤ (T \ L.away T S).card + S.card := by
  let U := T.filter (fun e ↦ L.src e ∈ S)
  let W := T.filter (fun e ↦ L.dst e ∈ S)
  have hc : (∑ v ∈ S, L.deg T v) ≤ U.card + W.card := by
    unfold U W
    rw [← sum_card_fiberwise_eq_card_filter, ← sum_card_fiberwise_eq_card_filter,
      ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro e he
    obtain ⟨heT, he'⟩ := mem_filter.mp he
    rcases he' with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨heT, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨heT, h⟩)
  have hu : U ∪ W ⊆ T \ L.away T S := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨ht', hsrc⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨ht', fun h ↦ (mem_away.mp h).2.1 hsrc⟩
    · obtain ⟨ht', hdst⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨ht', fun h ↦ (mem_away.mp h).2.2 hdst⟩
  have hi : L.IsForest (U ∩ W) :=
    ht.subset (Subset.trans inter_subset_left (filter_subset _ _))
  have hi' : (U ∩ W).card ≤ S.card := hi.card_le (by
    intro e he
    obtain ⟨he₁, he₂⟩ := mem_inter.mp he
    exact ⟨(mem_filter.mp he₁).2, (mem_filter.mp he₂).2⟩)
  rw [← card_union_add_card_inter] at hc
  exact hc.trans (Nat.add_le_add (card_le_card hu) hi')

variable [Fintype E]

/-- The deletion estimate for the labeled graph. The additional |S|
counts the isolated vertices deliberately retained in the definition
of the graph on edges away from S. -/
theorem exists_degree_tree (L : Multigraph V E) (g : V → ℕ) (hg : ∀ v, 2 ≤ g v)
    (hdel : ∀ S : Finset V,
      L.count (L.away univ S) ≤ 1 + (∑ v ∈ S, (g v - 2)) + S.card) :
    ∃ T, L.Spans T ∧ L.IsForest T ∧ ∀ v, L.deg T v ≤ g v := by
  have hc : L.count univ ≤ 1 := by simpa using hdel ∅
  have : Subsingleton (L.Components univ) := Fintype.card_le_one_iff_subsingleton.mp hc
  have hs : L.Spans univ := fun _ _ ↦ L.comp_eq.mp (Subsingleton.elim _ _)
  obtain ⟨T, ht⟩ := exists_optimal hs g
  refine ⟨T, ht.spans, ht.forest, ?_⟩
  intro z
  by_contra hn
  have hz : z ∈ L.overloaded g T := mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge hn⟩
  have hb : ∀ v, L.deg T v ≤ L.cap g T v := fun _ ↦ le_max_left _ _
  have hhigh : ∀ v ∈ L.overloaded g T, L.cap g T v ≤ L.deg T v := by
    intro v hv
    exact max_le le_rfl (mem_filter.mp hv).2.le
  obtain ⟨S, hsub, hstable, htight, hslack⟩ := ht.initial.extend hb hhigh
  -- The stopped set keeps every edge internal to its own component.
  have heq := hstable.exhausted hslack
  have hcount : L.count (L.away T S) ≤ 1 + (∑ v ∈ S, (g v - 2)) + S.card :=
    (L.count_le (fun _ _ h ↦ (heq _ _).mp h)).trans (hdel S)
  have hc₁ := L.forest_card ht.forest
  have hc₂ := L.forest_card (ht.forest.subset (away_subset (L := L) (S := S)))
  have hc₃ := card_sdiff_add_card_eq_card (away_subset (L := L) (A := T) (S := S))
  have hpos : 0 < L.count T := Fintype.card_pos_iff.mpr ⟨L.comp T z⟩
  have hdeg := ht.forest.deg_sum S
  -- Every marked degree is at least g and the original overload is strict.
  have hmore : (∑ v ∈ S, (g v - 2 + 2)) < ∑ v ∈ S, L.deg T v := by
    refine sum_lt_sum ?_ ⟨z, hsub hz, ?_⟩
    · intro v hv
      have hv' : g v ≤ L.deg T v := (le_max_right _ _).trans (htight _ hv)
      have := hg v
      omega
    · have := hg z
      omega
  have htwo : (∑ _v ∈ S, (2 : ℕ)) = S.card * 2 := sum_const_nat (fun _ _ ↦ rfl)
  rw [sum_add_distrib, htwo] at hmore
  omega

end Chvatal.Conflict.Multigraph
