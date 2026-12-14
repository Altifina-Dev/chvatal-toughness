import Chvatal.Join.Choice

/-!
# Levels, promotion lists and patches

The construction keeps an assignment through the current level.
An unassigned vertex has level `l + 1`. Repeatedly promoting an
eligible vertex or taking a patch ends because either operation
decreases the number of unassigned vertices. We keep the stopping
conditions from every earlier step.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {b f l i : ℕ} {H : ℕ → ℕ}

def Patch (G : SimpleGraph V) (b f : ℕ) (D : Finset V) : Prop :=
  D.Nonempty ∧ ∃ K ≤ G, ∀ x ∈ D, b ≤ (offers K D x).card ∧ (offers K D x).card ≤ f

structure Levels (V : Type*) where
  level : V → ℕ
  list : V → Finset V
  patches : Set (Finset V)

namespace Levels

variable (A : Levels V)

def users (x : V) := univ.filter (fun v ↦ x ∈ A.list v)

def eligible (G : SimpleGraph V) (f i : ℕ) (v : V) :=
  univ.filter (fun x ↦ G.Adj v x ∧ A.level x < i ∧ (A.users x).card < f)

def leftover (i : ℕ) := univ.filter (fun v ↦ i < A.level v)

@[simp] lemma mem_users {x y : V} : y ∈ A.users x ↔ x ∈ A.list y := by
  simp [users]

omit [DecidableEq V] in
@[simp] lemma mem_leftover {x : V} : x ∈ A.leftover i ↔ i < A.level x := by
  simp [leftover]

structure Closed (G : SimpleGraph V) (H : ℕ → ℕ) (b f i : ℕ) : Prop where
  stopList : ∀ v, i < A.level v → (A.eligible G f i v).card < b
  stopPatch : ∀ D ⊆ A.leftover i, D.card ≤ H i → ¬ Patch G b f D

structure Valid (G : SimpleGraph V) (H : ℕ → ℕ) (b f l i : ℕ) : Prop where
  bounds : ∀ x, 1 ≤ A.level x ∧ (A.level x ≤ i ∨ A.level x = l + 1)
  list_size : ∀ x, (A.list x).card ≤ b
  list_adj : ∀ x, ∀ y ∈ A.list x, G.Adj x y ∧ A.level y < A.level x
  load : ∀ x, (A.users x).card ≤ f
  blank : ∀ x, i < A.level x → A.list x = ∅
  disjoint : A.patches.PairwiseDisjoint id
  patches_ok : ∀ D ∈ A.patches, Patch G b f D ∧
    ∃ j, j ≤ i ∧ D.card ≤ H j ∧ ∀ x ∈ D, A.level x = j
  covered : ∀ x, A.level x ≤ i → (A.list x).card = b ∨ ∃ D ∈ A.patches, x ∈ D
  earlier : ∀ j, 1 ≤ j → j < i → A.Closed G H b f j

def add (i : ℕ) (D U : Finset V) : Levels V where
  level x := if x ∈ D then i else A.level x
  list x := if x ∈ D then U else A.list x
  patches := if U = ∅ then insert D A.patches else A.patches

variable {A : Levels V} {D U : Finset V}

structure Move (A : Levels V) (G : SimpleGraph V) (H : ℕ → ℕ)
    (b f i : ℕ) (D U : Finset V) : Prop where
  inside : D ⊆ A.leftover i
  nonempty : D.Nonempty
  patch : U = ∅ → Patch G b f D ∧ D.card ≤ H i
  promote : U ≠ ∅ → ∃ v, D = {v} ∧ U.card = b ∧ U ⊆ A.eligible G f i v

lemma Closed.move (hb : 0 < b) (h : ¬ A.Closed G H b f i) :
    ∃ D U, Move A G H b f i D U := by
  by_cases hn : ∀ v, i < A.level v → (A.eligible G f i v).card < b
  · have hh : ¬ ∀ D ⊆ A.leftover i, D.card ≤ H i → ¬ Patch G b f D :=
      fun hp ↦ h ⟨hn, hp⟩
    push Not at hh
    obtain ⟨D, hd, hs, hp⟩ := hh
    exact ⟨D, ∅, hd, hp.1, fun _ ↦ ⟨hp, hs⟩, fun he ↦ (he rfl).elim⟩
  · push Not at hn
    obtain ⟨v, hv, he⟩ := hn
    obtain ⟨U, hu, hc⟩ := exists_subset_card_eq he
    have hu' : U ≠ ∅ := (card_pos.mp (hc.symm ▸ hb)).ne_empty
    exact ⟨{v}, U, singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv⟩),
      singleton_nonempty _, fun h ↦ (hu' h).elim, fun _ ↦ ⟨v, rfl, hc, hu⟩⟩

lemma Move.smaller (m : Move A G H b f i D U) :
    ((A.add i D U).leftover i).card < (A.leftover i).card := by
  apply card_lt_card
  constructor
  · intro x hx
    by_cases h : x ∈ D
    · simp [add, h] at hx
    · simpa [add, h] using hx
  · intro h
    obtain ⟨x, hx⟩ := m.nonempty
    have hh := h (m.inside hx)
    simp [add, hx] at hh

lemma Move.users (m : Move A G H b f i D U) (x : V)
    (h : A.Valid G H b f l i) :
    A.users x ⊆ (A.add i D U).users x ∧ ((A.add i D U).users x).card ≤ f := by
  constructor
  · intro y hy
    by_cases hd : y ∈ D
    · have he := h.blank y (mem_filter.mp (m.inside hd)).2
      simp [he] at hy
    · simpa [add, hd] using hy
  · by_cases hx : x ∈ U
    · obtain ⟨v, rfl, _, hs⟩ := m.promote (ne_empty_of_mem hx)
      have hh := (mem_filter.mp (hs hx)).2.2.2
      have hsub : (A.add i {v} U).users x ⊆ insert v (A.users x) := by
        intro y hy
        by_cases he : y = v
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (by simpa [add, he] using hy))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans hh)
    · refine (card_le_card ?_).trans (h.load x)
      intro y hy
      by_cases hd : y ∈ D
      · simp [add, hd, hx] at hy
      · simpa [add, hd] using hy

lemma Move.stable (m : Move A G H b f i D U) (h : A.Valid G H b f l i)
    {j : ℕ} (hj : 1 ≤ j) (hji : j < i) : (A.add i D U).Closed G H b f j := by
  have hh := h.earlier _ hj hji
  have hsub : (A.add i D U).leftover j ⊆ A.leftover j := by
    intro x hx
    by_cases hd : x ∈ D
    · exact mem_filter.mpr ⟨mem_univ _, hji.trans (mem_filter.mp (m.inside hd)).2⟩
    · simpa [add, hd] using hx
  constructor
  · intro v hv
    have h₀ := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ v, hv⟩))).2
    refine lt_of_le_of_lt (card_le_card ?_) (hh.stopList _ h₀)
    intro x hx
    obtain ⟨hx', he, hx'', hc⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx', he, ?_, lt_of_le_of_lt (card_le_card (m.users x h).1) hc⟩
    by_cases hd : x ∈ D
    · simp [add, hd] at hx''
      omega
    · simpa [add, hd] using hx''
  · exact fun E he ↦ hh.stopPatch E (he.trans hsub)

lemma Move.valid (m : Move A G H b f i D U) (hi : 1 ≤ i) (h : A.Valid G H b f l i) :
    (A.add i D U).Valid G H b f l i := by
  have hold {x : V} (hx : A.level x ≤ i) : x ∉ D :=
    fun hd ↦ hx.not_gt (mem_filter.mp (m.inside hd)).2
  have hp {E : Finset V} (he : E ∈ A.patches) : Disjoint D E := by
    obtain ⟨_, j, hj, _, hl⟩ := h.patches_ok E he
    exact disjoint_left.mpr (fun x hx he ↦ hold ((hl x he).le.trans hj) hx)
  refine ⟨?_, ?_, ?_, fun x ↦ (m.users x h).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hd : x ∈ D
    · simp [add, hd, hi]
    · simpa [add, hd] using h.bounds x
  · intro x
    by_cases hd : x ∈ D
    · by_cases hu : U = ∅
      · simp [add, hd, hu]
      · obtain ⟨_, _, hc, _⟩ := m.promote hu
        simp [add, hd, hc]
    · simpa [add, hd] using h.list_size x
  · intro x y hy
    by_cases hd : x ∈ D
    · simp only [add, ite_eq_left hd] at hy
      obtain ⟨v, rfl, _, hs⟩ := m.promote (ne_empty_of_mem hy)
      obtain ⟨_, he, hl, _⟩ := mem_filter.mp (hs hy)
      have hd' := hold hl.le
      have hh := mem_singleton.mp hd
      subst x
      simp only [add, ite_eq_right hd', ite_eq_left hd]
      exact ⟨he, hl⟩
    · have hxy := h.list_adj x y (by simpa [add, hd] using hy)
      refine ⟨hxy.1, ?_⟩
      by_cases hy' : y ∈ D
      · have hv := (mem_filter.mp (m.inside hy')).2.trans hxy.2
        simpa [add, hd, hy'] using hv
      · simpa [add, hd, hy'] using hxy.2
  · intro x hx
    by_cases hd : x ∈ D
    · simp [add, hd] at hx
    · simp only [add, ite_eq_right hd] at hx ⊢
      exact h.blank x hx
  · intro E he E' he' hn
    by_cases hu : U = ∅
    · simp only [add, ite_eq_left hu, Set.mem_insert_iff] at he he'
      rcases he with rfl | he <;> rcases he' with rfl | he'
      · exact (hn rfl).elim
      · exact hp he'
      · exact (hp he).symm
      · exact h.disjoint he he' hn
    · simp only [add, ite_eq_right hu] at he he'
      exact h.disjoint he he' hn
  · intro E he
    by_cases hE : E ∈ A.patches
    · obtain ⟨h₁, j, hj, h₂, hh⟩ := h.patches_ok E hE
      refine ⟨h₁, j, hj, h₂, ?_⟩
      intro x hx
      simp [add, hold ((hh _ hx).le.trans hj), hh x hx]
    · have hu : U = ∅ := by
        by_contra hn
        simp [add, hn, hE] at he
      simp only [add, ite_eq_left hu, Set.mem_insert_iff, or_iff_left hE] at he
      subst E
      exact ⟨(m.patch hu).1, i, le_refl _, (m.patch hu).2, fun _ hx ↦ ite_eq_left hx⟩
  · intro x hx
    by_cases hd : x ∈ D
    · by_cases hu : U = ∅
      · exact Or.inr ⟨D, by simp [add, hu], hd⟩
      · obtain ⟨_, _, hc, _⟩ := m.promote hu
        exact Or.inl (by simp [add, hd, hc])
    · rcases h.covered x (by simpa [add, hd] using hx) with hx | ⟨E, he, hx⟩
      · exact Or.inl (by simpa [add, hd] using hx)
      · exact Or.inr ⟨E, by by_cases hu : U = ∅ <;> simp [add, hu, he], hx⟩
  · exact fun _ hj hji ↦ m.stable h hj hji

lemma close_level {A : Levels V} (hb : 0 < b) (hi : 1 ≤ i) (h : A.Valid G H b f l i) :
    ∃ B : Levels V, B.Valid G H b f l i ∧ B.Closed G H b f i := by
  by_cases hh : A.Closed G H b f i
  · exact ⟨A, h, hh⟩
  obtain ⟨D, U, m⟩ := Closed.move hb hh
  exact close_level hb hi (m.valid hi h)
termination_by (A.leftover i).card
decreasing_by exact m.smaller

lemma advance (hi : i < l) (h : A.Valid G H b f l i) (hc : 1 ≤ i → A.Closed G H b f i) :
    A.Valid G H b f l (i+1) := by
  refine ⟨?_, h.list_size, h.list_adj, h.load, ?_, h.disjoint, ?_, ?_, ?_⟩
  · intro x
    have := h.bounds x
    omega
  · exact fun x hx ↦ h.blank x (by omega)
  · intro D hd
    obtain ⟨h₁, j, hj, h₂⟩ := h.patches_ok D hd
    exact ⟨h₁, j, by omega, h₂⟩
  · intro x hx
    have := h.bounds x
    exact h.covered x (by omega)
  · intro j hj hji
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji) with h' | rfl
    · exact h.earlier j hj h'
    · exact hc hj

lemma through (G : SimpleGraph V) (H : ℕ → ℕ) (f : ℕ) (hb : 0 < b) (hl : i ≤ l) :
    ∃ A : Levels V, A.Valid G H b f l i ∧ (1 ≤ i → A.Closed G H b f i) := by
  induction i with
  | zero =>
    let A : Levels V := ⟨fun _ ↦ l+1, fun _ ↦ ∅, ∅⟩
    refine ⟨A, ?_, fun h ↦ (by omega)⟩
    constructor
    · intro x; simp [A]
    · intro x; simp [A]
    · intro x; simp [A]
    · intro x; simp [A, users]
    · intro x _; rfl
    · simp [A]
    · simp [A]
    · intro x; simp [A]
    · intro j _ hj; omega
  | succ i ih =>
    obtain ⟨A, h, hc⟩ := ih (by omega)
    have h' := advance hl h hc
    obtain ⟨B,hB,hcB⟩ := close_level hb (by omega) h'
    exact ⟨B,hB,fun _ ↦ hcB⟩

/-- All levels, patch witnesses and promotion lists, including both
stopping conditions at every level. -/
theorem exists_levels (G : SimpleGraph V) (H : ℕ → ℕ) (f l : ℕ) (hb : 0 < b) :
    ∃ A : Levels V, A.Valid G H b f l l ∧
      ∀ i, 1 ≤ i → i ≤ l → A.Closed G H b f i := by
  obtain ⟨A, h, hc⟩ := through G H f hb (le_refl l)
  refine ⟨A, h, ?_⟩
  intro i hi hl
  rcases hl.lt_or_eq with hh | rfl
  · exact h.earlier _ hi hh
  · exact hc hi

end Levels

end

end Chvatal.Modules
