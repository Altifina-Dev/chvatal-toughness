import Chvatal.Assembly.Cores

/-!
# Spaced covers on the remaining core vertices

All three colors used by the cover survive the earlier choices.
Restriction therefore preserves both the expansion into the first
color and the degree bounds into each color. We pull the conflict
relation back from the contacts of the complete module.
-/

namespace Chvatal.Assembly

open SimpleGraph Modules LocalHall
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)
    (R : Set V) (i : Idx D)

def rest := (embed D i) ⁻¹' R

def includeRest : rest D R i ↪ V :=
  (Function.Embedding.subtype (rest D R i)).trans (embed D i)

def tint (a : Fin 8) := target (rest D R i) (shade D i a)

def toContact : tint D R i 4 ↪ Contact D i where
  toFun x := ⟨x.val.val,x.property⟩
  inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Contact D i ↦ z.val) h))

lemma tint_apart {a b : Fin 8} (hne : a ≠ b) :
    Disjoint (tint D R i a) (tint D R i b) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (shade_apart D i hne) hx hy

lemma block (h : Ready.{u} d k C t f q (D.size i) γ c) (L : Choices D i)
    (hs : safe D ⊆ R) :
    BlockCover G (includeRest D R i) (tint D R i 2) (tint D R i 3) (tint D R i 4)
      (fun x y ↦ L.rel (toContact D R i x) (toContact D R i y)) := by
  intro P d' hp
  have ha : shade D i 2 ⊆ rest D R i := fun _ hx ↦ hs (.inr (.inl (.inl hx)))
  have hb : shade D i 3 ⊆ rest D R i := fun _ hx ↦ hs (.inr (.inl (.inr hx)))
  have hc : shade D i 4 ⊆ rest D R i := fun _ hx ↦ hs (.inr (.inr hx))
  refine h.spaced (J := (host D i).induce (rest D R i))
    (F := (factor D i).induce (rest D R i))
    (tint_apart D R i (by decide)) (tint_apart D R i (by decide))
    (tint_apart D R i (by decide)) (fun _ _ he ↦ factor_le D i he)
    (restrict_expansion (shade_expansion D i _) ha)
    (fun x ↦ (restrict_degree _).trans (factor_degree D i _))
    (fun x ↦ (shade_degree D i _ _).trans (Nat.cast_le.mpr (restrict_lower ha x)))
    (fun x ↦ (shade_degree D i _ _).trans (Nat.cast_le.mpr (restrict_lower hb x)))
    (fun x ↦ (shade_degree D i _ _).trans (Nat.cast_le.mpr (restrict_lower hc x)))
    (restrict_sparse (factor_sparse D i)) hp _ (fun x ↦ L.refl _)
    (fun _ _ he ↦ L.symm he) ?_
  intro x
  have hn := Set.ncard_le_ncard_of_injOn (toContact D R i)
    (s := {y | L.rel (toContact D R i x) (toContact D R i y)})
    (t := {z | L.rel (toContact D R i x) z}) (fun _ hy ↦ hy) (toContact D R i).injective.injOn
  have hm : 1 ≤ (D.size i : ℝ) := by exact_mod_cast h.positive
  exact (Nat.cast_le.mpr (hn.trans (L.few _))).trans ((Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)))

end

end Chvatal.Assembly
