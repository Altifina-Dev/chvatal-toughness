import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Ring.Parity

/-!
# The terminal network for the exit trees

Edges have labels, so parallel edges are distinct. Contraction keeps the
labels of the surviving edges. A solution specifies the selected edges.
Even degree at every nonterminal describes disjoint paths once the
terminal vertices are split back into the designated leaves.

After deleting the prescribed terminal, the remaining terminals and the
other ends of the prescribed edges must still have a common color under
every coloring constant along the remaining selected edges. This version
of connectivity allows solutions on opposite sides of a cut to be joined.
-/

namespace Chvatal.Access

variable {V E : Type*}

structure Network (V E : Type*) where
  active : Set E
  ends : E → Set V
  term : Set V

namespace Network

open scoped Classical

variable (N : Network V E)

def inc (x : V) := {e | e ∈ N.active ∧ x ∈ N.ends e}

def touches (A : Set V) := {e | e ∈ N.active ∧ ∃ x ∈ N.ends e, x ∈ A}

def cut (A : Set V) := N.touches A ∩ N.touches Aᶜ

def split (A : Set V) := (N.term ∩ A).Nonempty ∧ (N.term \ A).Nonempty

def internal (e : E) := ∀ x ∈ N.ends e, x ∉ N.term

structure Regular : Prop where
  pair : ∀ e ∈ N.active, ∃ x y, x ≠ y ∧ N.ends e = {x, y}
  large : ∀ x ∈ N.term, (N.inc x).ncard = 400
  small : ∀ x, x ∉ N.term → (N.inc x).ncard ≤ 3
  cuts : ∀ A, N.split A → 400 ≤ (N.cut A).ncard

structure Prescription (y : V) (B : Set E) : Prop where
  terminal : y ∈ N.term
  other : ∃ z ∈ N.term, z ≠ y
  allowed : B ⊆ N.inc y
  some : B.Nonempty
  cap : B.ncard ≤ 300

def targets (y : V) (B : Set E) :=
  {x | x ≠ y ∧ (x ∈ N.term ∨ ∃ e ∈ B, x ∈ N.ends e)}

def Same (c : V → Bool) (A : Set V) := ∀ x ∈ A, ∀ y ∈ A, c x = c y

def Respects (S : Set E) (y : V) (c : V → Bool) :=
  ∀ e ∈ S, y ∉ N.ends e → Same c (N.ends e)

structure Solution (y : V) (B S : Set E) : Prop where
  sub : S ⊆ N.active
  prescribed : S ∩ N.inc y = B
  cap : ∀ x ∈ N.term, (S ∩ N.inc x).ncard ≤ 300
  even : ∀ x, x ∉ N.term → Even (S ∩ N.inc x).ncard
  connected : ∀ c, N.Respects S y c → Same c (N.targets y B)

variable {N} {A : Set V} {x y z : V} {B S : Set E} {e : E}

lemma split.compl (h : N.split A) : N.split Aᶜ := by
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := h
  exact ⟨⟨y, hy, hy'⟩, ⟨x, hx, fun hn ↦ hn hx'⟩⟩

lemma cut_compl (N : Network V E) (A : Set V) : N.cut Aᶜ = N.cut A := by
  rw [cut, compl_compl, Set.inter_comm, cut]

lemma Regular.mate (h : N.Regular) (he : e ∈ N.inc x) :
    ∃ z, x ≠ z ∧ N.ends e = {x, z} := by
  obtain ⟨a, b, hn, eq⟩ := h.pair e he.1
  have hx := he.2
  rw [eq] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hn, eq⟩
  · exact ⟨a, hn.symm, by rw [eq, Set.pair_comm]⟩

lemma Solution.uses (sol : N.Solution y B S) (reg : N.Regular)
    (pre : N.Prescription y B) (hz : z ∈ N.term) (hne : z ≠ y) :
    (S ∩ N.inc z).Nonempty := by
  by_contra hn
  let c (u : V) := decide (u = z)
  have he (e) (he : e ∈ S) (x) (hx : x ∈ N.ends e) : x ≠ z := by
    intro eq
    exact hn ⟨e, he, sol.sub he, eq ▸ hx⟩
  have hc : N.Respects S y c := by
    intro e he' _ u hu v hv
    simp [c, he e he' u hu, he e he' v hv]
  obtain ⟨e, hb⟩ := pre.some
  obtain ⟨x, hx, hx'⟩ := reg.mate (pre.allowed hb)
  have hx'' : x ∈ N.ends e := by rw [hx']; exact .inr rfl
  have hsel : e ∈ S ∩ N.inc y := sol.prescribed.symm ▸ hb
  have h := sol.connected c hc z ⟨hne, .inl hz⟩ x ⟨hx.symm, .inr ⟨e, hb, hx''⟩⟩
  simp [c, he e hsel.1 x hx''] at h

end Network

end Chvatal.Access
