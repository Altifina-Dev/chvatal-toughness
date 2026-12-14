import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Forests avoiding conflicts (Lemma 2.5)

A component count decreases by at most one per edge. An edge preserving
the count continues to do so after further edges are added. We first
prove the selection theorem from these laws, then establish them in
`Chvatal.Conflict` for arbitrary endpoint maps, including parallel edges.

The proof minimizes one blocker count at a time. A recursive call keeps
the earlier choices intact by deleting the closed neighborhoods of
charged conflicts. On return, either the new edge joins two components
or it replaces one blocker without changing the components.
-/

namespace Chvatal.Conflict

open Finset

variable {E : Type*} [DecidableEq E]

/-- The properties of the number of components used in the exchange. -/
structure Count (E : Type*) [DecidableEq E] where
  c : Finset E → ℕ
  mono : ∀ {A B}, A ⊆ B → c B ≤ c A
  one : ∀ A e, c A ≤ c (insert e A) + 1
  span : ∀ {A B}, A ⊆ B → c A = c B → ∀ T, c (A ∪ T) = c (B ∪ T)

namespace Count

variable (M : Count E) {A B D S : Finset E} {e : E}

/-- Each edge contributes a full unit of rank. -/
def Indep (A : Finset E) : Prop := M.c A + A.card = M.c ∅

/-- Two sets span the same components after every further addition. -/
def Same (A B : Finset E) : Prop := ∀ T, M.c (A ∪ T) = M.c (B ∪ T)

variable {M}

lemma Same.count (h : M.Same A B) : M.c A = M.c B := by
  simpa using h ∅

lemma Same.trans (h : M.Same A B) (h' : M.Same B D) : M.Same A D :=
  fun T ↦ (h T).trans (h' T)

lemma Same.add (h : M.Same A B) (S : Finset E) : M.Same (A ∪ S) (B ∪ S) := by
  intro T
  simpa only [union_assoc] using h (S ∪ T)

lemma Same.card (h : M.Same A B) (ha : M.Indep A) (hb : M.Indep B) :
    A.card = B.card := by
  have := h.count
  unfold Indep at ha hb
  omega

lemma Indep.insert (ha : M.Indep A) (he : M.c (insert e A) < M.c A) :
    M.Indep (insert e A) := by
  have hmem : e ∉ A := by
    intro h
    rw [insert_eq_of_mem h] at he
    exact (lt_irrefl _) he
  have := M.one A e
  unfold Indep at *
  rw [card_insert_of_notMem hmem]
  omega

variable (M)

lemma cost (A S : Finset E) : M.c A ≤ M.c (A ∪ S) + S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [union_insert, card_insert_of_notMem he]
    have := M.one (A ∪ S) e
    omega

lemma subset_indep (ha : M.Indep A) (hs : S ⊆ A) : M.Indep (A \ S) := by
  have h₁ := M.cost (A \ S) S
  rw [sdiff_union_of_subset hs] at h₁
  have h₂ := M.cost ∅ (A \ S)
  rw [empty_union] at h₂
  unfold Indep at *
  have := card_sdiff_add_card_eq_card hs
  omega

lemma find_edge (h : M.c B < M.c A) : ∃ e ∈ B, M.c (insert e A) < M.c A := by
  by_contra hn
  have he : ∀ e ∈ B, M.c A = M.c (insert e A) := by
    intro e he
    exact le_antisymm (Nat.le_of_not_gt fun hlt ↦ hn ⟨e, he, hlt⟩)
      (M.mono (subset_insert _ _))
  have hs : ∀ S : Finset E, S ⊆ B → M.c A = M.c (A ∪ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S _ ih =>
      intro hsub
      rw [union_insert]
      refine (ih (Subset.trans (subset_insert _ _) hsub)).trans ?_
      simpa only [insert_union] using
        M.span (subset_insert e A) (he e (hsub (mem_insert_self _ _))) S
  have := M.mono (subset_union_right (s₁ := A) (s₂ := B))
  exact h.not_ge ((hs B (Subset.refl _)).le.trans this)

/-- If adding an edge lowers the count before a set of edges is
restored, but not afterwards, one restored edge can be replaced. -/
lemma exchange (hd : Disjoint A S) (hf : M.c (insert e A) < M.c A)
    (hb : M.c (insert e (A ∪ S)) = M.c (A ∪ S)) :
    ∃ s ∈ S, M.Same (A ∪ S) (insert e ((A ∪ S).erase s)) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    rw [union_empty] at hb
    exact (hf.ne hb).elim
  | @insert s S hs ih =>
    have hsa : s ∉ A := fun h ↦ disjoint_left.mp hd h (mem_insert_self _ _)
    have hdis : Disjoint (insert s A) S := by
      exact disjoint_insert_left.mpr ⟨hs, disjoint_insert_right.mp hd |>.2⟩
    rw [union_insert, ← insert_union] at hb
    by_cases h : M.c (insert e (insert s A)) < M.c (insert s A)
    · obtain ⟨t, ht, hswap⟩ := ih hdis h hb
      exact ⟨t, mem_insert_of_mem ht, by rw [union_insert, ← insert_union]; exact hswap⟩
    have h₁ := M.mono (subset_insert e (insert s A))
    have h₂ : insert e A ⊆ insert e (insert s A) :=
      insert_subset_insert e (subset_insert _ _)
    have h₃ := M.mono h₂
    have h₄ := M.one A s
    have hswap : M.Same (insert s A) (insert e A) := by
      intro T
      exact (M.span (subset_insert _ _) (by omega : M.c (insert s A) =
        M.c (insert e (insert s A))) T).trans (M.span h₂ (by omega) T).symm
    refine ⟨s, mem_insert_self _ _, ?_⟩
    rw [union_insert, erase_insert (by simp [hs, hsa])]
    simpa only [insert_union] using hswap.add S

end Count

/-- A conflict is a pair of distinct edges, in either order. -/
structure Conflicts (E : Type*) where
  rel : E → E → Prop
  symm : ∀ {e f}, rel e f → rel f e
  irrefl : ∀ e, ¬ rel e e

namespace Conflicts

open scoped Classical

variable (C : Conflicts E)

/-- Pairwise compatibility. -/
def Free (A : Finset E) : Prop := ∀ e ∈ A, ∀ f ∈ A, ¬ C.rel e f

/-- Edges surviving deletion of both endpoints of each conflict
and of all their neighbors in the conflict graph. -/
def Safe (H : Finset (E × E)) (e : E) : Prop :=
  ∀ p ∈ H, e ≠ p.1 ∧ ¬ C.rel e p.1 ∧ e ≠ p.2 ∧ ¬ C.rel e p.2

/-- We store each charged conflict in one of its two orientations. -/
def Valid (H : Finset (E × E)) : Prop :=
  ∀ p ∈ H, C.rel p.1 p.2 ∧ (p.2, p.1) ∉ H

/-- Add the conflicts between an edge and its blockers. -/
def charge (H : Finset (E × E)) (e : E) (S : Finset E) :=
  H ∪ S.image (fun s ↦ (e, s))

variable {C} {H : Finset (E × E)} {e f : E} {A B S : Finset E}

lemma Valid.charge_of_safe (hv : C.Valid H) (he : C.Safe H e)
    (hs : ∀ s ∈ S, C.rel e s) : C.Valid (charge H e S) := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · refine ⟨(hv _ hp).1, ?_⟩
    intro hr
    rcases mem_union.mp hr with hr | hr
    · exact (hv _ hp).2 hr
    obtain ⟨s, _, h⟩ := mem_image.mp hr
    exact (he _ hp).2.2.1 (congrArg Prod.fst h)
  obtain ⟨s, hS, rfl⟩ := mem_image.mp hp
  refine ⟨hs _ hS, ?_⟩
  intro hr
  rcases mem_union.mp hr with hr | hr
  · exact (he _ hr).2.2.1 rfl
  obtain ⟨t, _, h⟩ := mem_image.mp hr
  have hes : e = s := congrArg Prod.fst h
  subst e
  exact C.irrefl s (hs _ hS)

lemma safe_charge (hf : C.Safe H f)
    (hs : ∀ s ∈ S, f ≠ s ∧ ¬ C.rel f s) (he : f ≠ e) (hne : ¬ C.rel f e) :
    C.Safe (charge H e S) f := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact hf _ hp
  obtain ⟨s, hS, rfl⟩ := mem_image.mp hp
  exact ⟨he, hne, hs _ hS⟩

lemma Safe.old (hf : C.Safe (charge H e S) f) : C.Safe H f :=
  fun _ hp ↦ hf _ (mem_union_left _ hp)

lemma Safe.avoid (hf : C.Safe (charge H e S) f) {s} (hs : s ∈ S) :
    f ≠ e ∧ ¬ C.rel f e ∧ f ≠ s ∧ ¬ C.rel f s :=
  hf (e, s) (mem_union_right _ (mem_image_of_mem _ hs))

lemma Free.insert (ha : C.Free A) (he : ∀ a ∈ A, ¬ C.rel e a) :
    C.Free (insert e A) := by
  intro x hx y hy
  rcases mem_insert.mp hx with hx' | hx' <;> rcases mem_insert.mp hy with hy' | hy'
  · subst x y
    exact C.irrefl _
  · subst x
    exact he _ hy'
  · subst y
    exact fun h ↦ he _ hx' (C.symm h)
  · exact ha _ hx' _ hy'

lemma Free.union (ha : C.Free A) (hb : C.Free B)
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ C.rel a b) : C.Free (A ∪ B) := by
  intro x hx y hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact ha _ hx _ hy
  · exact hc _ hx _ hy
  · exact fun h ↦ hc _ hy _ hx (C.symm h)
  · exact hb _ hx _ hy

omit [DecidableEq E] in
lemma Free.subset (ha : C.Free A) (hs : S ⊆ A) : C.Free S :=
  fun _ hx _ hy ↦ ha _ (hs hx) _ (hs hy)

variable [Fintype E] (C)

/-- All edges left after the specified deletions. -/
noncomputable def remaining (H : Finset (E × E)) := univ.filter (C.Safe H)

/-- The hypothesis of Lemma 2.5. -/
def DeletionBound (M : Count E) : Prop :=
  ∀ H, C.Valid H → M.c (C.remaining H) ≤ M.c univ + H.card

end Conflicts

open Conflicts
open scoped Classical

variable {M : Count E} {C : Conflicts E} {A B D S : Finset E}
  {H : Finset (E × E)} {e f : E}

structure Good (M : Count E) (C : Conflicts E) (H : Finset (E × E)) (A : Finset E) : Prop where
  indep : M.Indep A
  free : C.Free A
  safe : ∀ a ∈ A, C.Safe H a

lemma Good.remove (ha : Good M C H A)
    (hlt : M.c (insert e A) < M.c A)
    (hs : S = A.filter (C.rel e)) :
    Good M C (charge H e S) (A \ S) := by
  have hsub : S ⊆ A := hs ▸ filter_subset _ _
  refine ⟨M.subset_indep ha.indep hsub, ha.free.subset sdiff_subset, ?_⟩
  intro a h
  obtain ⟨ha', hns⟩ := mem_sdiff.mp h
  refine safe_charge (ha.safe _ ha') ?_ ?_ ?_
  · intro s hs'
    exact ⟨fun h ↦ hns (h.symm ▸ hs'), ha.free _ ha' _ (hsub hs')⟩
  · intro h'
    subst a
    rw [insert_eq_of_mem ha'] at hlt
    exact (lt_irrefl _) hlt
  · intro h'
    apply hns
    rw [hs]
    exact mem_filter.mpr ⟨ha', C.symm h'⟩

lemma Good.restore (hb : Good M C H B) (hs : S ⊆ B)
    (hd : Good M C (charge H e S) D) (hsame : M.Same (B \ S) D) :
    M.Same B (D ∪ S) ∧ Good M C H (D ∪ S) := by
  have hspan := hsame.add S
  rw [sdiff_union_of_subset hs] at hspan
  have hdis : Disjoint D S := disjoint_left.mpr fun _ h h' ↦
    ((hd.safe _ h).avoid h').2.2.1 rfl
  refine ⟨hspan, ?_, hd.free.union (hb.free.subset hs)
    (fun _ hx _ hy ↦ ((hd.safe _ hx).avoid hy).2.2.2), ?_⟩
  · have hcard := hsame.card (M.subset_indep hb.indep hs) hd.indep
    unfold Count.Indep
    rw [card_union_of_disjoint hdis, ← hcard, card_sdiff_add_card_eq_card hs, ← hspan.count]
    exact hb.indep
  · intro a ha
    rcases mem_union.mp ha with h | h
    · exact (hd.safe _ h).old
    · exact hb.safe _ (hs h)

lemma Count.Same.improves (hs : M.Same A B) (h : M.c (insert e A) < M.c A) :
    M.c (insert e B) < M.c B := by
  have he := hs {e}
  rw [union_singleton, union_singleton] at he
  rw [← hs.count, ← he]
  exact h

lemma Good.swap (ha : Good M C H A) {s} (hs : s ∈ A)
    (hf : C.Safe H f) (hn : f ∉ A) (hc : ∀ a ∈ A, ¬ C.rel f a)
    (hsame : M.Same A (insert f (A.erase s))) :
    Good M C H (insert f (A.erase s)) := by
  refine ⟨?_, (ha.free.subset (erase_subset _ _)).insert
    (fun a h ↦ hc a (mem_of_mem_erase h)), ?_⟩
  · have hpos := card_pos.mpr ⟨s, hs⟩
    have hcard := ha.indep
    unfold Count.Indep at hcard ⊢
    rw [← hsame.count, card_insert_of_notMem (fun h ↦ hn (mem_of_mem_erase h)),
      card_erase_of_mem hs]
    omega
  · intro a h
    rcases mem_insert.mp h with rfl | h
    · exact hf
    · exact ha.safe _ (mem_of_mem_erase h)

structure Candidate (M : Count E) (C : Conflicts E) (H : Finset (E × E))
    (A B : Finset E) (e : E) : Prop where
  good : Good M C H B
  same : M.Same A B
  safe : C.Safe H e
  improves : M.c (insert e B) < M.c B

variable [Fintype E]

lemma best (hdel : C.DeletionBound M) (hv : C.Valid H) (ha : Good M C H A)
    (hgap : M.c univ + H.card < M.c A) :
    ∃ B e, Candidate M C H A B e ∧
      ∀ D f, Candidate M C H A D f →
        (B.filter (C.rel e)).card ≤ (D.filter (C.rel f)).card := by
  let P (n : ℕ) := ∃ B e, Candidate M C H A B e ∧ (B.filter (C.rel e)).card = n
  have hex : ∃ n, P n := by
    obtain ⟨e, he, h⟩ := M.find_edge ((hdel H hv).trans_lt hgap)
    exact ⟨_, A, e, ⟨ha, fun _ ↦ rfl, (mem_filter.mp he).2, h⟩, rfl⟩
  obtain ⟨B, e, hc, hcard⟩ := Nat.find_spec hex
  exact ⟨B, e, hc, fun D f h ↦ hcard.le.trans (Nat.find_min' hex ⟨D, f, h, rfl⟩)⟩

/-- As long as the remaining deficit exceeds the number of charged
conflicts, we can change representatives within the same span and
find an unblocked augmenting edge. -/
theorem augment (hdel : C.DeletionBound M) (hv : C.Valid H) (ha : Good M C H A)
    (hgap : M.c univ + H.card < M.c A) :
    ∃ B e, Candidate M C H A B e ∧ ∀ b ∈ B, ¬ C.rel e b := by
  generalize hsize : A.card = n
  induction n using Nat.strong_induction_on generalizing A H with
  | h n ih =>
    obtain ⟨B, e, cand, hmin⟩ := best hdel hv ha hgap
    let S := B.filter (C.rel e)
    have hsub : S ⊆ B := filter_subset _ _
    by_cases h : S.Nonempty
    · obtain ⟨s₀, hs₀⟩ := h
      -- Charge one conflict for each blocker. This deletes exactly
      -- that many edges of B and increases its count by the same amount.
      have hvalid : C.Valid (charge H e S) :=
        hv.charge_of_safe cand.safe (fun _ hs ↦ (mem_filter.mp hs).2)
      have hrem : Good M C (charge H e S) (B \ S) :=
        cand.good.remove cand.improves rfl
      have hcards := card_sdiff_add_card_eq_card hsub
      have hlen := cand.same.card ha.indep cand.good.indep
      have hpos := card_pos.mpr (show S.Nonempty from ⟨s₀, hs₀⟩)
      have hlt : (B \ S).card < n := by omega
      have hgap' : M.c univ + (charge H e S).card < M.c (B \ S) := by
        have hbound : (charge H e S).card ≤ H.card + S.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        have h₁ := ha.indep
        have h₂ := hrem.indep
        unfold Count.Indep at h₁ h₂
        omega
      obtain ⟨D, f, cand', clear⟩ := ih _ hlt hvalid hrem hgap' rfl
      obtain ⟨hspan, hgood⟩ := cand.good.restore hsub cand'.good cand'.same
      have hclear : ∀ b ∈ D ∪ S, ¬ C.rel f b := by
        intro b hb
        rcases mem_union.mp hb with hb | hb
        · exact clear _ hb
        · exact (cand'.safe.avoid hb).2.2.2
      by_cases hg : M.c (insert f (D ∪ S)) < M.c (D ∪ S)
      · exact ⟨_, f, ⟨hgood, cand.same.trans hspan, cand'.safe.old, hg⟩, hclear⟩
      -- Otherwise f replaces a restored blocker while preserving the span.
      have hdis : Disjoint D S := disjoint_left.mpr fun _ h h' ↦
        ((cand'.good.safe _ h).avoid h').2.2.1 rfl
      have heq : M.c (insert f (D ∪ S)) = M.c (D ∪ S) :=
        le_antisymm (M.mono (subset_insert _ _)) (Nat.le_of_not_gt hg)
      obtain ⟨s, hs, hswap⟩ := M.exchange hdis cand'.improves heq
      have hmem : f ∉ D ∪ S := by
        intro hf
        rcases mem_union.mp hf with hf | hf
        · exact cand'.improves.ne (congrArg M.c (insert_eq_of_mem hf))
        · exact (cand'.safe.avoid hf).2.2.1 rfl
      let F := insert f ((D ∪ S).erase s)
      have hbetter : Candidate M C H A F e :=
        ⟨hgood.swap (mem_union_right _ hs) cand'.safe.old hmem hclear hswap,
          cand.same.trans (hspan.trans hswap), cand.safe,
          (hspan.trans hswap).improves cand.improves⟩
      have hsubset : F.filter (C.rel e) ⊆ S.erase s := by
        intro x hx
        obtain ⟨hx, hrel⟩ := mem_filter.mp hx
        rcases mem_insert.mp hx with hx | hx
        · subst x
          exact ((cand'.safe.avoid hs).2.1 (C.symm hrel)).elim
        obtain ⟨hne, hx⟩ := mem_erase.mp hx
        rcases mem_union.mp hx with hx | hx
        · exact (((cand'.good.safe _ hx).avoid hs).2.1 (C.symm hrel)).elim
        · exact mem_erase.mpr ⟨hne, hx⟩
      have hbad : S.card ≤ (S.erase s).card :=
        (hmin _ _ hbetter).trans (card_le_card hsubset)
      rw [card_erase_of_mem hs] at hbad
      omega
    · exact ⟨B, e, cand, fun b hb he ↦ h ⟨b, mem_filter.mpr ⟨hb, he⟩⟩⟩

/-- The component-count form of the conflict lemma. -/
theorem exists_basis (hdel : C.DeletionBound M) :
    ∃ B, M.Indep B ∧ C.Free B ∧ M.c B = M.c univ := by
  let P (n : ℕ) := ∃ A, M.Indep A ∧ C.Free A ∧ M.c A = n
  have hex : ∃ n, P n :=
    ⟨_, ∅, by simp [Count.Indep], by simp [Free], rfl⟩
  obtain ⟨A, hi, hf, heq⟩ := Nat.find_spec hex
  refine ⟨A, hi, hf, le_antisymm ?_ (M.mono (subset_univ _))⟩
  by_contra hn
  have hv : C.Valid ∅ := by simp [Valid]
  have ha : Good M C ∅ A := ⟨hi, hf, by simp [Safe]⟩
  obtain ⟨B, e, cand, clear⟩ := augment hdel hv ha (by simpa using Nat.lt_of_not_ge hn)
  have hlo : Nat.find hex ≤ M.c (insert e B) :=
    Nat.find_min' hex ⟨_, cand.good.indep.insert cand.improves,
      cand.good.free.insert clear, rfl⟩
  exact cand.improves.not_ge ((cand.same.count.symm.trans heq).le.trans hlo)

end Chvatal.Conflict
