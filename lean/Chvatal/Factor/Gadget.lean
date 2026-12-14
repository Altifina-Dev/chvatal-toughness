import Chvatal.TutteCut
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The matching gadget for an even regular factor

Each original vertex receives f copies and one incidence for each edge
at the vertex. We use darts so the two incidences of an edge are paired
by the reversal involution.
-/

namespace Chvatal.Factor

open SimpleGraph TutteCut

variable {V : Type*} {G : SimpleGraph V} {f : ℕ}

abbrev Node (G : SimpleGraph V) (f : ℕ) := (V × Fin f) ⊕ G.Dart

def linked (G : SimpleGraph V) (f : ℕ) : Node G f → Node G f → Prop
  | .inl _, .inl _ => False
  | .inl p, .inr d => p.1 = d.fst
  | .inr d, .inl p => p.1 = d.fst
  | .inr d, .inr e => d.symm = e

def gadget (G : SimpleGraph V) (f : ℕ) : SimpleGraph (Node G f) where
  Adj := linked G f
  symm := by
    constructor
    rintro (p|d) (q|e) h
    · exact h
    · exact h
    · exact h
    · change d.symm = e at h
      rw [← h]
      exact d.symm_symm
  loopless := by
    constructor
    rintro (p|d)
    · exact id
    · exact d.symm_ne

lemma link {x y : Node G f} : (gadget G f).Adj x y ↔ linked G f x y := Iff.rfl

lemma even_nodes [Finite V] (G : SimpleGraph V) (h : Even f) :
    Even (Nat.card (Node G f)) := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, G.dart_card_eq_twice_card_edges]
  exact (h.mul_left _).add (even_two_mul _)

end Chvatal.Factor
