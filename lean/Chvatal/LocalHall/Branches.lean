import Chvatal.LocalHall.Triples
import Chvatal.LocalHall.PivotScale

/-!
# Branching through the triples for the last rotations

At each position divide the private pivots into three groups of size p.
The first two groups distinguish the at most two names starting there.
The last group is for positions reached as children. A child determines
its triple and its parent, so distinct nodes never use a common pivot.
-/

noncomputable section

namespace Chvatal.LocalHall

open Cells Finset SimpleGraph
open scoped Classical

variable {V N : Type*} {F : SimpleGraph V} {B C Y : Set V} {β : ℝ} {f p R : ℕ}

abbrev Word (p : ℕ) := List (Fin p × Fin 2)

def role (tag : N → Fin 2) (n : N) (l : Word p) : Fin 3 :=
  if l = [] then (tag n).castSucc else 2

def slot (tag : N → Fin 2) (n : N) (l : Word p) (j : Fin p) : Fin (3*p) :=
  finProdFinEquiv (role tag n l, j)

theorem tag_names [Finite N] (x : N → V) (h : ∀ v, {n | x n = v}.ncard ≤ 2) :
    ∃ tag : N → Fin 2, Function.Injective fun n => (x n, tag n) := by
  let W (v : V) := {n | x n = v}
  have hh (v) : Nonempty (↥(W v) ↪ Fin 2) := by
    let _ := Fintype.ofFinite (W v)
    exact Function.Embedding.nonempty_iff_card_le.mpr (by simpa [W] using h v)
  let e (v) := (hh v).some
  let tag (n : N) := e (x n) ⟨n, rfl⟩
  have he {n : N} {v : V} (hv : x n = v) : tag n = e v ⟨n, hv⟩ := by subst v; rfl
  refine ⟨tag, ?_⟩
  intro i j hij
  obtain ⟨hx, ht⟩ := Prod.mk.inj hij
  rw [he hx, he (rfl : x j = x j)] at ht
  exact congrArg Subtype.val ((e _).injective ht)

structure Branches (T : Triples F B C β f) (K : Access V) (Y : Set V)
    (x : N → V) (p R : ℕ) where
  tag : N → Fin 2
  unique : Function.Injective fun n => (x n, tag n)
  pivot : ↥Y × Fin (3*p) ↪ T.centers
  step : ∀ i, (pivot i).val ∈ K.step i.1.val
  adj : ∀ i, F.Adj i.1.val (pivot i).val
  other : ∀ i j, (T.side (pivot i, j)).val ≠ i.1.val
  triple : ∀ i, (T.side i).val ∈ K.step i.1.val
  outside : ∀ n, x n ∉ T.centers
  near : ∀ n v, v ∈ K.ball (x n) (2*R) → v ∉ T.centers → v ∈ Y

namespace Branches

variable {T : Triples F B C β f} {K : Access V} {x : N → V}
    (A : Branches T K Y x p R)

def place (n : N) : Word p → V
  | [] => x n
  | h :: l =>
    if hv : place n l ∈ Y then
      (T.side (A.pivot (⟨place n l, hv⟩, slot A.tag n l h.1), h.2)).val
    else x n

theorem location (n : N) (l : Word p) (hl : l.length ≤ R) :
    A.place n l ∈ K.ball (x n) (2*l.length) ∧ A.place n l ∉ T.centers ∧ A.place n l ∈ Y := by
  induction l with
  | nil =>
    have hh := K.center (x n) 0
    exact ⟨hh, A.outside n, A.near n _ (K.center _ _) (A.outside n)⟩
  | cons h l ih =>
    rw [List.length_cons] at hl ⊢
    obtain ⟨hb, _, hy⟩ := ih (by omega)
    rw [place, dite_eq_left hy]
    let i : ↥Y × Fin (3*p) := (⟨A.place n l, hy⟩, slot A.tag n l h.1)
    let w := T.side (A.pivot i, h.2)
    have h₁ : (A.pivot i).val ∈ K.ball (x n) (2*l.length + 1) :=
      K.step_ball.mpr ⟨_, hb, A.step i⟩
    have h₂ : w.val ∈ K.ball (x n) (2*(l.length+1)) := by
      rw [Nat.mul_succ]
      exact K.step_ball.mpr ⟨_, h₁, A.triple _⟩
    have hout : w.val ∉ T.centers := fun hw =>
      Set.disjoint_left.mp T.apart (T.subset hw) w.property
    exact ⟨h₂, hout, A.near n _ (K.ball_mono _ (by omega) h₂) hout⟩

def atNode (n : N) (l : Word p) (hl : l.length ≤ R) (j : Fin p) : ↥Y × Fin (3*p) :=
  (⟨A.place n l, (A.location n l hl).2.2⟩, slot A.tag n l j)

theorem child (n : N) (l : Word p) (hl : l.length ≤ R) (h : Fin p × Fin 2) :
    A.place n (h :: l) = (T.side (A.pivot (A.atNode n l hl h.1), h.2)).val := by
  rw [place, dite_eq_left (A.location n l hl).2.2]
  rfl

theorem unique_node {n m : N} {l k : Word p} (hl : l.length ≤ R) (hk : k.length ≤ R)
    (he : A.place n l = A.place m k) (hr : role A.tag n l = role A.tag m k) :
    n = m ∧ l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil =>
      have ht : A.tag n = A.tag m := by simpa [role] using hr
      exact ⟨A.unique (Prod.ext he ht), rfl⟩
    | cons h k =>
      have hh : (A.tag n).val = 2 := congrArg Fin.val (show (A.tag n).castSucc = 2 from hr)
      omega
  | cons i l ih =>
    cases k with
    | nil =>
      have hh : (A.tag m).val = 2 := congrArg Fin.val (show (A.tag m).castSucc = 2 from hr.symm)
      omega
    | cons j k =>
      rw [List.length_cons] at hl hk
      have hl' : l.length ≤ R := by omega
      have hk' : k.length ≤ R := by omega
      rw [A.child n l hl', A.child m k hk'] at he
      obtain ⟨hp, hs⟩ := Prod.mk.inj (T.side.injective (Subtype.ext he))
      have ht := A.pivot.injective hp
      obtain ⟨hy, hz⟩ := Prod.mk.inj ht
      obtain ⟨hr', he'⟩ := Prod.mk.inj (finProdFinEquiv.injective hz)
      obtain ⟨hn, hw⟩ := ih hl' hk' (congrArg (fun z : Y => z.val) hy) hr'
      exact ⟨hn, congrArg₂ List.cons (Prod.ext he' hs) hw⟩

abbrev Node (N : Type*) (p R : ℕ) := {w : N × Word p // w.2.length < R}

def pivots : Node N p R × Fin p ↪ T.centers where
  toFun i := A.pivot (A.atNode i.1.val.1 i.1.val.2 i.1.property.le i.2)
  inj' := by
    intro i j he
    obtain ⟨hy, hz⟩ := Prod.mk.inj (A.pivot.injective he)
    obtain ⟨hr, hj⟩ := Prod.mk.inj (finProdFinEquiv.injective hz)
    obtain ⟨hn, hw⟩ := A.unique_node i.1.property.le j.1.property.le
      (congrArg (fun z : Y => z.val) hy) hr
    exact Prod.ext (Subtype.ext (Prod.ext hn hw)) hj

end Branches

end Chvatal.LocalHall
