import Chvatal.Access.Parents
import Chvatal.Access.Transport

/-!
# Exit lists

For each reserved tree assign three distinct neighbors to every possible
exit. Three applications of Hall's theorem suffice, forbidding each of the
earlier choices for the same exit. Distinct targets for the actual exits
will follow from a final matching after choosing the leaves.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V J I : Type*} {G F : SimpleGraph V} {S : Set V} {U : J → Set V}
    {f k : ℕ}

/-- Only the factor edges into the attachment sets U are needed. -/
structure ExitLists (F : SimpleGraph V) (S : Set V) (U : J → Set V) (k : ℕ) where
  entries : J → V → Set V
  valid : ∀ j x, entries j x ⊆ F.neighborSet x ∩ U j
  size : ∀ j, ∀ x ∈ S, (entries j x).ncard = 3
  count : ∀ j y, {x | y ∈ entries j x}.ncard ≤ 3 * k

namespace ExitLists

variable [Finite V]

lemma one_tree (F : SimpleGraph V) (S U : Set V) (hf : 0 < f)
    (degree : ∀ v, (F.neighborSet v).ncard ≤ f)
    (many : ∀ x ∈ S, f ≤ ((F.neighborSet x ∩ U).ncard - 2) * k) :
    ∃ B : V → Set V, (∀ x, B x ⊆ F.neighborSet x ∩ U) ∧
      (∀ x ∈ S, (B x).ncard = 3) ∧ ∀ y, {x | y ∈ B x}.ncard ≤ 3 * k := by
  let N (x : S) := F.neighborSet x ∩ U
  have pick (A : S → Set V) (small : ∀ x, (A x).ncard ≤ 2) :
      ∃ g : S → V, (∀ x, g x ∈ N x \ A x) ∧ ∀ y, {x | g x = y}.ncard ≤ k := by
    refine assignMarks _ hf ?_ ?_
    · intro x
      have := Set.ncard_le_ncard_sdiff_add_ncard (N x) (A x)
      refine (many x x.property).trans (Nat.mul_le_mul_right _ ?_)
      change (N x).ncard - 2 ≤ (N x \ A x).ncard
      have := small x
      omega
    · intro y
      refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
        (degree y)
      exact fun _ h ↦ Adj.symm h.1.1
  obtain ⟨a, ha, ca⟩ := pick (fun _ ↦ ∅) (by simp)
  obtain ⟨b, hb, cb⟩ := pick (fun x ↦ {a x}) (by simp)
  obtain ⟨c, hc, cc⟩ := pick (fun x ↦ {b x, a x}) (by
    intro x
    exact (Set.ncard_insert_le _ _).trans (by simp))
  let D (x : S) : Set V := {c x, b x, a x}
  let B (z : V) := {y | ∃ x : S, x.val = z ∧ y ∈ D x}
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro z y ⟨x, rfl, h | h | h⟩
    · exact (show y = c x from h).symm ▸ (hc x).1
    · exact (show y = b x from h).symm ▸ (hb x).1
    · exact (show y = a x from h).symm ▸ (ha x).1
  · intro x hx
    let u : S := ⟨x, hx⟩
    have he : B x = D u := by
      ext y
      exact ⟨by rintro ⟨v, h, hv⟩; exact (show v = u from Subtype.ext h) ▸ hv,
        fun h ↦ ⟨u, rfl, h⟩⟩
    rw [he]
    unfold D
    rw [Set.ncard_insert_of_notMem (hc u).2, Set.ncard_insert_of_notMem (hb u).2,
      Set.ncard_singleton]
  · intro y
    have hs : {x | y ∈ B x} ⊆ Subtype.val '' ({x | c x = y} ∪ {x | b x = y} ∪ {x | a x = y}) := by
      rintro z ⟨x, rfl, h | h | h⟩
      · exact ⟨x, .inl (.inl (Eq.symm h)), rfl⟩
      · exact ⟨x, .inl (.inr (Eq.symm h)), rfl⟩
      · exact ⟨x, .inr (Eq.symm h), rfl⟩
    refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (cc y) (cb y))) (ca y)).trans_eq (by ring))

theorem prepare (F : SimpleGraph V) (S : Set V) (U : J → Set V) (hf : 0 < f)
    (degree : ∀ v, (F.neighborSet v).ncard ≤ f)
    (many : ∀ j, ∀ x ∈ S, f ≤ ((F.neighborSet x ∩ U j).ncard - 2) * k) :
    Nonempty (ExitLists F S U k) := by
  choose B valid size count using fun j ↦ one_tree F S (U j) hf degree (many j)
  exact ⟨⟨B, valid, size, count⟩⟩

variable (B : ExitLists F S U k)

def touched (W : CycleSwitch G) (j : J) : Set V :=
  {y | ∃ x ∈ W.exits, y ∈ B.entries j x}

lemma touched_size (W : CycleSwitch G) (hs : W.vertices ⊆ S) (j : J) :
    (B.touched W j).ncard ≤ 9 :=
  cover (n := 3) (k := 3) W.exits (B.entries j) W.exits_ncard.le
    (fun x hx ↦ (B.size j x (hs (W.exits_subset hx))).le)

def allExits (W : I → CycleSwitch G) : Set V := {x | ∃ i, x ∈ (W i).exits}

/-- After removing conflicts between switches each target occurs on lists
of at most three actual exits, since they all come from a single switch. -/
theorem match_exits (W : I → CycleSwitch G) (hs : ∀ i, (W i).vertices ⊆ S) (j : J)
    (disj : Pairwise fun i i' ↦ Disjoint (B.touched (W i) j) (B.touched (W i') j)) :
    ∃ p : allExits W → V, Function.Injective p ∧
      ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j := by
  let N (x : allExits W) := B.entries j x.val
  have hl (x) : 3 ≤ (N x).ncard * 1 := by
    obtain ⟨i, hi⟩ := x.property
    unfold N
    rw [B.size _ _ (hs i ((W i).exits_subset hi))]
  have hr (y) : {x | y ∈ N x}.ncard ≤ 3 := by
    rcases ({x | y ∈ N x} : Set (allExits W)).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h, Set.ncard_empty]; decide
    obtain ⟨i, hi⟩ := a.property
    refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      (W i).exits_ncard.le
    intro x hx
    obtain ⟨b, hb⟩ := x.property
    have he : i = b := by
      by_contra hn
      exact Set.disjoint_left.mp (disj hn) ⟨a.val, hi, ha⟩ ⟨x.val, hb, hx⟩
    exact he.symm ▸ hb
  obtain ⟨p, hp, hc⟩ := assignMarks N (by decide : 0 < 3) hl hr
  refine ⟨p, ?_, fun x ↦ B.valid j _ (hp x)⟩
  intro x y he
  exact Set.ncard_le_one_iff_subsingleton.mp (hc (p y))
    (show x ∈ {x | p x = p y} from he) (show y ∈ {x | p x = p y} from rfl)

end ExitLists

end Chvatal.Access
