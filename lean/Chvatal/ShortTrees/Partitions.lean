import Chvatal.ShortTrees.Pieces

/-!
# Partitions from distinct children

Assign s + 1 distinct children per singleton globally. In every nonempty
set of singletons, some vertex has at most one child inside the set.
Peeling such a vertex gives a rank that decreases along each selected
arc between singletons. Following children therefore ends in a piece.
-/

namespace Chvatal.ShortTrees

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P B : Finset V}
    {s m a R : ℕ} {F : Finset (Finset V)} {J : V → Finset V}

lemma exists_outer (h : (↑B : Set V).PairwiseDisjoint J) (hn : B.Nonempty) :
    ∃ x ∈ B, (J x ∩ B).card ≤ 1 := by
  by_contra hbad
  have hh : ∀ x ∈ B, 1 < (J x ∩ B).card :=
    fun x hx ↦ Nat.lt_of_not_ge (fun h ↦ hbad ⟨x, hx, h⟩)
  let A (x : V) := J x ∩ B
  have hd : (↑B : Set V).PairwiseDisjoint A :=
    fun _ hx _ hy hne ↦ (h hx hy hne).mono inter_subset_left inter_subset_left
  have hsub : B.biUnion A ⊆ B := biUnion_subset.mpr fun _ _ ↦ inter_subset_right
  have hc := card_le_card hsub
  rw [card_biUnion hd] at hc
  have hlt : (∑ _x ∈ B, (1 : ℕ)) < ∑ x ∈ B, (A x).card :=
    sum_lt_sum_of_nonempty hn hh
  have hsz : (∑ _x ∈ B, (1 : ℕ)) = B.card := by simp
  exact hlt.not_ge (hc.trans hsz.ge)

lemma exists_rank (h : (↑B : Set V).PairwiseDisjoint J)
    (hj : ∀ x ∈ B, (J x).card = s + 1) :
    ∃ r : V → ℕ, ∀ x ∈ B, s ≤ ((J x).filter (fun y ↦ y ∈ B → r y < r x)).card := by
  generalize he : B.card = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hn : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ ↦ 0, by simp⟩
    obtain ⟨x, hx, hs⟩ := exists_outer h hn
    have hlt := (card_erase_lt_of_mem hx).trans_eq he
    have hd : (↑(B.erase x) : Set V).PairwiseDisjoint J :=
      fun _ hu _ hv ↦ h (mem_of_mem_erase hu) (mem_of_mem_erase hv)
    obtain ⟨r, hr⟩ := ih _ hlt hd (fun v hv ↦ hj v (mem_of_mem_erase hv)) rfl
    let r' (v : V) := if v = x then 0 else r v + 1
    refine ⟨r', ?_⟩
    intro v hv
    by_cases hve : v = x
    · subst v
      have hh := card_sdiff_add_card_inter (J x) B
      have hc := hj _ hx
      have hsub : J x \ B ⊆ (J x).filter (fun y ↦ y ∈ B → r' y < r' x) := by
        intro y hy
        obtain ⟨hy', hyb⟩ := mem_sdiff.mp hy
        exact mem_filter.mpr ⟨hy', fun h ↦ (hyb h).elim⟩
      exact le_trans (by omega : s ≤ (J x \ B).card) (card_le_card hsub)
    · refine (hr v (mem_erase.mpr ⟨hve, hv⟩)).trans (card_le_card ?_)
      intro y hy
      obtain ⟨hy', hr'⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy', fun hyb ↦ ?_⟩
      by_cases hyx : y = x
      · simp [r', hyx, hve]
      · simpa [r', hyx, hve] using hr' (mem_erase.mpr ⟨hyx, hyb⟩)

/-- Selected arcs have distinct targets, even across indices. -/
structure Children (G : SimpleGraph V) (P B : Finset V) (s : ℕ) where
  child : Fin s → V → V
  rank : V → ℕ
  good : ∀ i x, x ∈ B → G.Adj x (child i x) ∧ child i x ∈ P
  inj : ∀ i j x y, x ∈ B → y ∈ B → child i x = child j y → i = j ∧ x = y
  down : ∀ i x, x ∈ B → child i x ∈ B → rank (child i x) < rank x

lemma get_children (hb : Bare G m a B) (h : Expands G P R)
    (hr : (s + 1) * (m + a) ≤ R) : Nonempty (Children G P B s) := by
  obtain ⟨J, hd, hj⟩ := hb.children h hr
  obtain ⟨r, hrank⟩ := exists_rank hd (fun _ hx ↦ (hj _ hx).1)
  let A (x : V) := (J x).filter (fun y ↦ y ∈ B → r y < r x)
  have he : ∀ x ∈ B, Nonempty (Fin s ↪ ↥(A x)) := by
    intro x hx
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hrank x hx
  let f (i : Fin s) (x : V) := if hx : x ∈ B then
    ((Classical.choice (he x hx)) i).val else x
  have hf : ∀ i x, x ∈ B → f i x ∈ A x := by
    intro i x hx
    unfold f
    rw [dite_eq_left hx]
    exact Subtype.property _
  refine ⟨f, r, ?_, ?_, ?_⟩
  · intro i x hx
    exact (mem_filter.mp ((hj x hx).2 (mem_filter.mp (hf i x hx)).1)).symm
  · intro i j x y hx hy heq
    have hxy : x = y := by
      by_contra hn
      have hi := (mem_filter.mp (hf i x hx)).1
      have hj' := (mem_filter.mp (hf j y hy)).1
      exact disjoint_left.mp (hd hx hy hn) hi (heq ▸ hj')
    subst y
    simp only [f, dite_eq_left hx] at heq
    exact ⟨(Classical.choice (he x hx)).injective (Subtype.ext heq), rfl⟩
  · exact fun i x hx ↦ (mem_filter.mp (hf i x hx)).2

/-- Following the specified outgoing arcs terminates when outside B. -/
def follow (B : Finset V) (f : V → V) (r : V → ℕ)
    (h : ∀ x ∈ B, f x ∈ B → r (f x) < r x) (x : V) : V :=
  if _hx : x ∈ B then follow B f r h (f x) else x
termination_by if x ∈ B then r x + 1 else 0
decreasing_by
  rw [ite_eq_left _hx]
  split
  · exact Nat.succ_lt_succ (h x _hx ‹_›)
  · omega

lemma follow_law {f : V → V} {r : V → ℕ}
    (h : ∀ x ∈ B, f x ∈ B → r (f x) < r x) (x : V) :
    (x ∈ B → follow B f r h x = follow B f r h (f x)) ∧
    (x ∉ B → follow B f r h x = x) := by
  rw [follow]
  by_cases hx : x ∈ B <;> simp [hx]

variable (C : Children G P B s)

def Children.root (i : Fin s) := follow B (C.child i) C.rank (C.down i)

lemma Children.root_spec (i : Fin s) (c : V → Bool)
    (hc : ∀ x ∈ B, c x = c (C.child i x)) {x : V} (hx : x ∈ P) :
    C.root i x ∈ P ∧ C.root i x ∉ B ∧ c x = c (C.root i x) := by
  generalize he : C.rank x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x ∈ B
    · have hstep : C.root i x = C.root i (C.child i x) := (follow_law (C.down i) x).1 h
      rw [hstep, hc x h]
      have hp := (C.good i x h).2
      by_cases hy : C.child i x ∈ B
      · exact ih _ ((C.down i x h hy).trans_eq he) hp rfl
      · have hh : C.root i (C.child i x) = C.child i x :=
          (follow_law (C.down i) _).2 hy
        rw [hh]
        exact ⟨hp, hy, rfl⟩
    · have hh : C.root i x = x := (follow_law (C.down i) _).2 h
      rw [hh]
      exact ⟨hx, h, rfl⟩

/-- A partition is the family of nonempty fibers of a label map. -/
def Large (P : Finset V) (m : ℕ) (b : V → V) : Prop :=
  ∀ x ∈ P, m ≤ (P.filter (fun y ↦ b y = b x)).card

/-- A coloring constant on pieces and selected arcs is constant on
every fiber of b. This suffices to restore the contracted forest. -/
def Contracts (B P : Finset V) (F : Finset (Finset V)) (b f : V → V) : Prop :=
  ∀ c : V → Bool, (∀ D ∈ F, ∀ x ∈ D, ∀ y ∈ D, c x = c y) →
    (∀ x ∈ B, c x = c (f x)) → ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y

lemma get_partition [Nonempty V] (pack : Packing G m a P F B) (hm : 0 < m) (i : Fin s) :
    ∃ b, Large P m b ∧ Contracts B P F b (C.child i) := by
  have hd : ∀ x, ∃ D : Finset V, x ∈ P → D ∈ F ∧ C.root i x ∈ D := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨hy, hn, _⟩ := C.root_spec i (fun _ ↦ false) (fun _ _ ↦ rfl) hx
      have hy' := (show P ⊆ B ∪ F.biUnion id from pack.cover.ge) hy
      obtain ⟨D, hd, hm⟩ := mem_biUnion.mp ((mem_union.mp hy').resolve_left hn)
      exact ⟨D, fun _ ↦ ⟨hd, hm⟩⟩
    · exact ⟨∅, fun h ↦ (hx h).elim⟩
  choose D hD using hd
  have hrep : ∀ U : Finset V, ∃ v, U ∈ F → v ∈ U := by
    -- A partition is requested only when P is nonempty.
    intro U
    by_cases hu : U ∈ F
    · obtain ⟨y, hy⟩ := card_pos.mp (hm.trans_le (pack.good _ hu).1)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨Classical.choice ‹Nonempty V›, fun h ↦ (hu h).elim⟩
  choose p hp using hrep
  let b (x : V) := p (D x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have hdx := (hD x hx).1
    refine (pack.good _ hdx).1.trans (card_le_card ?_)
    intro y hy
    have hy' : y ∈ F.biUnion id := mem_biUnion.mpr ⟨D x, hdx, hy⟩
    have hyP : y ∈ P := by
      rw [← pack.cover]
      exact mem_union_right _ hy'
    have hny : y ∉ B := fun h ↦ disjoint_left.mp pack.disj h hy'
    have he : C.root i y = y := (follow_law (C.down i) _).2 hny
    obtain ⟨hdy, hmem⟩ := hD y hyP
    rw [he] at hmem
    refine mem_filter.mpr ⟨hyP, congrArg p ?_⟩
    by_contra hn
    exact disjoint_left.mp (pack.apart hdy hdx hn) hmem hy
  · intro c hc hchild x hx y hy he
    have hx' := C.root_spec i c hchild hx
    have hy' := C.root_spec i c hchild hy
    obtain ⟨hdx, hm₁⟩ := hD x hx
    obtain ⟨hdy, hm₂⟩ := hD y hy
    calc
      c x = c (C.root i x) := hx'.2.2
      _ = c (b x) := hc _ hdx _ hm₁ _ (hp _ hdx)
      _ = c (b y) := congrArg c he
      _ = c (C.root i y) := hc _ hdy _ (hp _ hdy) _ hm₂
      _ = c y := hy'.2.2.symm

end Chvatal.ShortTrees
