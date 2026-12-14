import Chvatal.Modules.Patches

/-!
# An ordinary family for the first choice of Section 5

Four collections of lists suffice for the first draw. A vertex
belongs to at most f lists in each collection. We count repeated
lists just once, since they impose the same condition.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G K F : SimpleGraph V}
    {b f l ℓ : ℕ} {H : ℕ → ℕ} {A : Levels V}

structure Bank (B : Set (Finset V)) (b f a : ℕ) : Prop where
  size : ∀ W ∈ B, b ≤ W.card ∧ W.card ≤ f
  count : ∀ x, {W | W ∈ B ∧ x ∈ W}.ncard ≤ a

variable {B C : Set (Finset V)} {a a' : ℕ}

omit [DecidableEq V] [Fintype V] in
lemma Bank.union (hb : Bank B b f a) (hc : Bank C b f a') : Bank (B ∪ C) b f (a + a') := by
  constructor
  · intro W hw
    exact hw.elim (hb.size W) (hc.size W)
  · intro x
    have he : {W | W ∈ B ∪ C ∧ x ∈ W} =
        {W | W ∈ B ∧ x ∈ W} ∪ {W | W ∈ C ∧ x ∈ W} := by
      ext W
      exact or_and_right
    rw [he]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hb.count _) (hc.count _))

def row (B : Set (Finset V)) : ↥B → Finset V := Subtype.val

def sizes (B : Set (Finset V)) (i : ↥B) := i.val.card

lemma Bank.ordinary (hb : Bank B b f a) (hl : ℓ ≤ b) (ha : a ≤ b^4) :
    Ordinary ℓ (row B) (sizes B) := by
  refine ⟨fun _ ↦ le_refl _, fun i ↦ hl.trans (hb.size i.val i.property).1, ?_⟩
  intro x r
  let T := tests (row B) (sizes B) x r
  by_cases hn : T.Nonempty
  case neg =>
    change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact Nat.zero_le _
  obtain ⟨i, hi⟩ := hn
  have hr : b ≤ r := (hb.size _ i.property).1.trans_eq (mem_filter.mp hi).2
  have hsub : Subtype.val '' (↑T : Set ↥B) ⊆ {W | W ∈ B ∧ x ∈ W} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.property, (mem_filter.mp (mem_filter.mp hz).1).2⟩
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at h
  exact h.trans ((hb.count x).trans (ha.trans (Nat.pow_le_pow_left hr _)))

omit [DecidableEq V] [Fintype V] in
lemma Bank.maxLength (hb : Bank B b f a) (i : ↥B) : sizes B i ≤ f :=
  (hb.size _ i.property).2

/-- A list can be specified by one row of a set-valued map. -/
def rows (D : V → Finset V) (b : ℕ) := D '' {v | b ≤ (D v).card}

lemma bank_rows {D : V → Finset V} (hs : ∀ v, (D v).card ≤ f)
    (hc : ∀ x, (univ.filter (fun v ↦ x ∈ D v)).card ≤ a) : Bank (rows D b) b f a := by
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv, hs v⟩
  · intro x
    have hh : {W | W ∈ rows D b ∧ x ∈ W} ⊆
        D '' (↑(univ.filter (fun v ↦ x ∈ D v)) : Set V) := by
      rintro _ ⟨⟨v, _, rfl⟩, hx⟩
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    apply (Set.ncard_le_ncard hh).trans
    apply (Set.ncard_image_le).trans
    rw [Set.ncard_coe_finset]
    exact hc x

lemma bank_nbrs {F : SimpleGraph V} (h : ∀ x, (offers F univ x).card ≤ f) :
    Bank (rows (offers F univ) b) b f f := by
  refine bank_rows h ?_
  intro x
  refine (card_le_card ?_).trans (h x)
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hv).2).2.symm⟩

def firstBank (A : Levels V) (F K : SimpleGraph V) (b f : ℕ) : Set (Finset V) :=
  rows (offers F univ) b ∪ rows (offers K univ) b ∪ rows A.list b ∪ rows A.users f

lemma firstBank_ok (h : A.Valid G H b f l l) (hk : A.Merged G K b f)
    (hdeg : ∀ x, (F.neighborSet x).ncard = f) (hbf : b ≤ f) :
    Bank (firstBank A F K b f) b f (4 * f) := by
  have hb₁ : Bank (rows (offers F univ) b) b f f := by
    refine bank_nbrs ?_
    intro x
    rw [Join.offers_card, coe_univ, Set.inter_univ, hdeg]
  have hb₂ := bank_nbrs (b := b) hk.maxDegree
  have hb₃ : Bank (rows A.list b) b f f :=
    bank_rows (fun x ↦ (h.list_size _).trans hbf) (fun x ↦ h.load x)
  have hb₄ : Bank (rows A.users f) b f f := by
    have h' : Bank (rows A.users f) f f f := by
      apply bank_rows h.load
      intro x
      refine (card_le_card ?_).trans ((h.list_size x).trans hbf)
      intro y hy
      exact A.mem_users.mp (mem_filter.mp hy).2
    exact ⟨fun W hw ↦ ⟨hbf.trans (h'.size W hw).1, (h'.size W hw).2⟩, h'.count⟩
  rw [show 4 * f = f + f + f + f by omega]
  exact ((hb₁.union hb₂).union hb₃).union hb₄

lemma factor_rows (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hbf : b ≤ f) (x : V) : offers F univ x ∈ firstBank A F K b f := by
  refine Or.inl (Or.inl (Or.inl ⟨x, ?_, rfl⟩))
  change b ≤ (offers F univ x).card
  rwa [Join.offers_card, coe_univ, Set.inter_univ, hdeg]

lemma factor_lists (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hbf : b ≤ f) (A : Levels V) (K : SimpleGraph V) :
    FactorLists F f (row (firstBank A F K b f)) (sizes (firstBank A F K b f)) := by
  intro x
  refine ⟨⟨offers F univ x, factor_rows hdeg hbf x⟩, ?_, ?_⟩
  · ext y
    change y ∈ offers F univ x ↔ F.Adj x y
    exact mem_filter.trans (and_iff_right (mem_univ _))
  · change (offers F univ x).card = f
    rw [Join.offers_card, coe_univ, Set.inter_univ, hdeg]

end

end Chvatal.Modules
