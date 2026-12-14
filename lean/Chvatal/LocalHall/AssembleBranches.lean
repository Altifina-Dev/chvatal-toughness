import Chvatal.LocalHall.Leaves

/-!
# Constructing the tree for every ordinary name

The parent set consists of the positions near the names, except for
the reserved centers. At any side of a triple, forbid its own center.
All possible subsequent positions are again in the parent set.
-/

noncomputable section

namespace Chvatal.LocalHall

open Cells Finset SimpleGraph
open scoped Classical

variable {V E N : Type*} {F : SimpleGraph V} {B C : Set V} {β : ℝ} {f t u M : ℕ}

namespace Triples

variable (T : Triples F B C β f)

def ban (v : V) : V :=
  if h : ∃ i, (T.side i).val = v then h.choose.1.val else v

theorem ban_side (i) : T.ban (T.side i).val = i.1.val := by
  have hh : ∃ j, (T.side j).val = (T.side i).val := ⟨i,rfl⟩
  rw [ban, dite_eq_left hh, T.side.injective (Subtype.ext hh.choose_spec)]

variable [Fintype V] [Fintype E] [Finite N]

def parents (K : Access V) (x : N → V) (R : ℕ) :=
  K.near (Set.range x) (2*R) \ T.centers

theorem branches (tail head : E → V) (K : Access V) (x : N → V)
    (ht : PivotScale t) (hu : 2 ≤ u) (hell : 1000 ≤ ell t u) (hM : u ≤ M)
    (hdeg : ∀ v, ((K.step v).card : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) + 1)
    (harc : ∀ e, head e ∈ K.step (tail e)) (hsp : Density tail head M ((t : ℝ) ^ (0.001 : ℝ)))
    (hlist : ∀ v, (t : ℝ) ≤ ({e | tail e = v}.ncard : ℝ))
    (htarget : ∀ e, head e ∈ T.centers) (hadj : ∀ e, F.Adj (tail e) (head e))
    (htriple : ∀ i, (T.side i).val ∈ K.step i.1.val)
    (hout : ∀ n, x n ∉ T.centers) (hx : ∀ v, {n | x n = v}.ncard ≤ 2)
    (hn : ∀ v, ({n | x n ∈ K.ball v (pivotRadius t u + 2 * rotationDepth t u)}.ncard : ℝ) ≤
      (u : ℝ) ^ (0.55 : ℝ)) :
    Nonempty (Branches T K (T.parents K x (rotationDepth t u)) x
      (pivotCount t) (rotationDepth t u)) := by
  let Y := T.parents K x (rotationDepth t u)
  have hc (v) :
      ((Set.range x ∩ ↑(K.ball v (pivotRadius t u + 2 * rotationDepth t u))).ncard : ℝ) ≤
        (u : ℝ) ^ (0.55 : ℝ) := by
    refine le_trans ?_ (hn v)
    refine Nat.cast_le.mpr ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := x)))
    rintro y ⟨⟨n,rfl⟩, hy⟩
    exact ⟨n, hy, rfl⟩
  obtain ⟨a, ha⟩ := pivots tail head K (Set.range x) Y T.ban ht hu hell hM
    hdeg harc hsp (fun v _ => hlist v) Set.sdiff_subset hc
  have htarget' (i) : a i ∈ T.centers := by
    obtain ⟨e, _, he⟩ := (ha i).2
    exact he ▸ htarget e
  let pivot : ↥Y × Fin (3 * pivotCount t) ↪ T.centers :=
    ⟨fun i => ⟨a i, htarget' i⟩, fun _ _ he => a.injective (congrArg Subtype.val he)⟩
  obtain ⟨tag, htag⟩ := tag_names x hx
  refine ⟨tag, htag, pivot, ?_, ?_, ?_, htriple, hout,
    fun n v hv h => ⟨⟨x n, ⟨n, rfl⟩, hv⟩, h⟩⟩
  · intro i
    obtain ⟨e, he, he'⟩ := (ha i).2
    change a i ∈ K.step i.1.val
    rw [← he, ← he']
    exact harc e
  · intro i
    obtain ⟨e, he, he'⟩ := (ha i).2
    change F.Adj i.1.val (a i)
    rw [← he, ← he']
    exact hadj e
  · intro i j hh
    exact (ha i).1 (((T.ban_side (pivot i,j)).symm).trans (congrArg T.ban hh))

end Triples

end Chvatal.LocalHall
