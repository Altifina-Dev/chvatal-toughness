import Chvatal.Access.OneLevel
import Chvatal.Choices

/-!
# Parent edges and reverse searches

Use one bounded assignment of parents for all levels at once.
A reverse step may also stay in place. The reverse search of length i
therefore counts every possible starting point at distance at most i.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {rank : V → ℕ} {S T A : Set V} {f d l : ℕ}

def listed (rank : V → ℕ) (l : ℕ) (S A : Set V) : Set V :=
  {x | rank x < l ∧ x ∉ S ∧ x ∉ A}

/-- Lists have already been restricted to the second reserve T.
No lists are needed on the first reserve S or on patch starts A. -/
structure Lists (G : SimpleGraph V) (rank : V → ℕ) (l : ℕ) (S T A : Set V) (d f : ℕ) where
  entries : listed rank l S A → Set V
  valid : ∀ x, ∀ y ∈ entries x, G.Adj x.val y ∧ y ∈ T ∧ rank y < rank x.val
  size : ∀ x, f ≤ d * (entries x).ncard
  count : ∀ y, {x | y ∈ entries x}.ncard ≤ f

structure Parents (G : SimpleGraph V) (rank : V → ℕ) (l : ℕ) (S T A : Set V) (d : ℕ) where
  edge : V → V → Prop
  step : ∀ x ∈ listed rank l S A, ∃ y, edge x y ∧ G.Adj x y ∧ y ∈ T ∧ rank y < rank x
  count : ∀ y, {x | edge x y}.ncard ≤ d

theorem Lists.parents [Finite V] (L : Lists G rank l S T A d f) (hf : 0 < f) :
    Nonempty (Parents G rank l S T A d) := by
  obtain ⟨p, hp, hc⟩ := assignMarks L.entries hf (k := d)
    (fun x ↦ by rw [mul_comm]; exact L.size x) L.count
  let e (x y : V) := x ∈ Subtype.val '' {z | p z = y}
  refine ⟨⟨e, fun x hx ↦ ⟨p ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩,
    L.valid _ _ (hp ⟨x, hx⟩)⟩, ?_⟩⟩
  intro y
  exact (Set.ncard_image_le (Set.toFinite _)).trans (hc y)

namespace Parents

variable (P : Parents G rank l S T A d) {m n : ℕ} {W : Set V} {x y : V}

def back : ℕ → Set V → Set V
  | 0, W => W
  | n+1, W => {x | ∃ y ∈ back n W, x ∈ insert y {z | P.edge z y}}

lemma extend (h : x ∈ P.back n W) : x ∈ P.back (n+1) W :=
  ⟨x, h, Set.mem_insert _ _⟩

lemma mono (h : m ≤ n) : P.back m W ⊆ P.back n W := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact fun _ hx ↦ P.extend (ih hx)

lemma start (hx : x ∈ W) : x ∈ P.back n W := P.mono (Nat.zero_le n) hx

lemma advance (h : P.edge x y) (hn : m < n) (hy : y ∈ P.back m W) :
    x ∈ P.back n W := P.mono hn ⟨y, hy, .inr h⟩

lemma bound [Finite V] (n : ℕ) (W : Set V) :
    (P.back n W).ncard ≤ W.ncard * (d+1)^n := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [back, pow_succ, ← mul_assoc]
    exact cover (P.back n W) (fun y ↦ insert y {z | P.edge z y}) ih fun y _ ↦
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (P.count y))

end Parents

end Chvatal.Access
