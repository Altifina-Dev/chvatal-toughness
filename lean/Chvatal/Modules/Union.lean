import Chvatal.Modules.Bank
import Chvatal.SparsePower

/-!
# Disjoint unions for repeated selection

Keep each graph and its factor on their own vertex type.
The dependent sum places them in the ambient graph used by
the simultaneous selection theorem. An injection from the sum
to the original vertex set lets the lists extend beyond its image.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

universe u

variable {B : Type u} {Z : B → Type u}

def inc (Z : B → Type u) (i : B) : Z i ↪ Sigma Z :=
  ⟨Sigma.mk i, fun _ _ he ↦ by cases he; rfl⟩

def graphs (G : ∀ i, SimpleGraph (Z i)) : SimpleGraph (Sigma Z) where
  Adj v w := ∃ i x y, (G i).Adj x y ∧ inc Z i x = v ∧ inc Z i y = w
  symm := ⟨by
    rintro v w ⟨i, x, y, he, rfl, rfl⟩
    exact ⟨i, y, x, he.symm, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro v ⟨i, x, y, he, rfl, hh⟩
    exact he.ne ((inc Z i).injective hh.symm)⟩

variable {G F : ∀ i, SimpleGraph (Z i)}

lemma comap_graphs (G : ∀ i, SimpleGraph (Z i)) (i : B) :
    (graphs G).comap (inc Z i) = G i := by
  ext x y
  constructor
  · rintro ⟨j, a, b, he, hx, hy⟩
    have hij : j = i := congrArg Sigma.fst hx
    subst j
    rwa [← (inc Z i).injective hx, ← (inc Z i).injective hy]
  · exact fun h ↦ ⟨i, x, y, h, rfl, rfl⟩

lemma graphs_mono (h : ∀ i, F i ≤ G i) : graphs F ≤ graphs G := by
  rintro _ _ ⟨i, x, y, he, rfl, rfl⟩
  exact ⟨i, x, y, h i he, rfl, rfl⟩

variable [Fintype B] [∀ i, Fintype (Z i)] [DecidableEq (Sigma Z)] {f : ℕ}

omit [Fintype B] in
lemma graph_parts (G : ∀ i, SimpleGraph (Z i)) : Parts (graphs G) (inc Z) := by
  constructor
  · rintro ⟨i, x⟩
    exact ⟨i, in_scope (inc Z i) x⟩
  · intro i j hn
    refine disjoint_left.mpr ?_
    intro z hi hj
    obtain ⟨x, rfl⟩ := mem_scope.mp hi
    obtain ⟨y, he⟩ := mem_scope.mp hj
    exact hn (congrArg Sigma.fst he.symm)
  · intro i z hz w he
    obtain ⟨j, x, y, he, rfl, rfl⟩ := he
    obtain ⟨a, ha⟩ := mem_scope.mp hz
    have hij : i = j := congrArg Sigma.fst ha
    subst i
    exact in_scope _ _

omit [DecidableEq (Sigma Z)] in
lemma degree_graphs (h : ∀ i x, ((F i).neighborSet x).ncard = f) (z : Sigma Z) :
    ((graphs F).neighborSet z).ncard = f := by
  obtain ⟨i, x⟩ := z
  have he := (graph_parts F).degree_all (le_refl _) i x
  rw [comap_graphs] at he
  exact he.symm.trans (h i x)

end

end Chvatal.Modules
