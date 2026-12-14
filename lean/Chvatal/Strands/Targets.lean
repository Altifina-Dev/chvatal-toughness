import Chvatal.LocalHall.PivotScale
import Chvatal.Thinning.Scale
import Chvatal.MakeSwitch.Volume

/-!
# The two thinned lists in a core

A Boolean distinguishes the arcs towards A from those towards W. The
support graph forgets multiplicities. All sparsity calculations use the
original labelled arcs.
-/

noncomputable section

namespace Chvatal.Strands

open SimpleGraph Finset Thinning LocalHall
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {A W : Set V} {t M : ℕ}

def targets (A W : Set V) (b : Bool) := if b then W else A

structure Routing (F : SimpleGraph V) (A W : Set V) (t M : ℕ) where
  head : Trial V Bool t → V
  target : ∀ i, head i ∈ targets A W i.2.1
  factor : ∀ i, F.Adj i.1 (head i)
  degree : ∀ v, ((univ.filter fun i ↦ i.1 = v ∨ head i = v).card : ℝ) ≤
    (t : ℝ) ^ (1.001 : ℝ) - 2
  sparse : Density Prod.fst head M ((t : ℝ) ^ (0.001 : ℝ))

namespace Routing

theorem of_selected (ht : 2 ≤ t) (space : 4 ≤ (t : ℝ) ^ (0.000999 : ℝ))
    {u : Trial V Bool t → V} (hu : Selected F (targets A W) t M u
      ((t : ℝ) ^ (1.000001 : ℝ) - 1) ((t : ℝ) ^ (0.00001 : ℝ))) :
    Nonempty (Routing F A W t M) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  refine ⟨u, fun i ↦ (hu.1 i).1, fun i ↦ (hu.1 i).2, ?_, ?_⟩
  · intro v
    have hh := mul_le_mul_of_nonneg_right space
      (Real.rpow_nonneg (Nat.cast_nonneg t) (1.000001 : ℝ))
    rw [← Real.rpow_add (zero_lt_one.trans_le ht'),
      show (0.000999 : ℝ) + 1.000001 = 1.001 by norm_num] at hh
    linarith [hu.2.1 v, Real.one_le_rpow ht' (show (0 : ℝ) ≤ 1.000001 by norm_num)]
  · intro X hX
    have he : {e | e.1 ∈ X ∧ u e ∈ X} =
        (↑(univ.filter fun e ↦ e.1 ∈ X ∧ u e ∈ X) : Set (Trial V Bool t)) := by ext; simp
    rw [he, Set.ncard_coe_finset]
    exact (hu.2.2 X hX).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)) (by positivity))

variable (D : Routing F A W t M)

def metric := Cells.Access.ofArcs Prod.fst D.head

def graph : SimpleGraph V where
  Adj x y := ∃ i, (i.1 = x ∧ D.head i = y) ∨ (i.1 = y ∧ D.head i = x)
  symm := ⟨by rintro x y ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, h | h⟩ <;> exact (D.factor i).ne (h.1.trans h.2.symm)⟩

lemma sub : D.graph ≤ F := by
  rintro x y ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact D.factor i
  · exact (D.factor i).symm

lemma edge (i) : D.graph.Adj i.1 (D.head i) := ⟨i, .inl ⟨rfl, rfl⟩⟩

lemma step {x y} (e : D.graph.Adj x y) : y ∈ D.metric.step x := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e
  · exact Cells.Access.arc_step Prod.fst D.head i
  · exact D.metric.symm _ _ (Cells.Access.arc_step Prod.fst D.head i)

lemma small (v) : ((D.metric.step v).card : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) - 1 :=
  Cells.Access.ofArcs_degree Prod.fst D.head (fun v ↦ by linarith [D.degree v]) v

def towards (b : Bool) (i : V × Fin t) := D.head (i.1, b, i.2)

lemma density (b) : Density Prod.fst (D.towards b) M ((t : ℝ) ^ (0.001 : ℝ)) := by
  intro X hX
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn
    (fun i ↦ (i.1, b, i.2)) ?_ ?_)) (D.sparse X hX)
  · exact fun _ h ↦ h
  · intro a _ c _ he
    exact Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).2

end Routing

lemma list_size (x : V) (t : ℕ) :
    t ≤ {e : V × Fin t | e.1 = x}.ncard := by
  refine le_trans ?_ (Set.ncard_le_ncard (show Set.range (fun k : Fin t ↦ (x,k)) ⊆
    {e : V × Fin t | e.1 = x} from by rintro _ ⟨k, rfl⟩; rfl))
  rw [Set.ncard_range_of_injective (fun a b h ↦ (Prod.mk.inj h).2), Nat.card_fin]

omit [Fintype V] in
lemma in_ball {K : SimpleGraph V} (L : Cells.Access V)
    (step : ∀ x y, K.Adj x y → y ∈ L.step x) (x : V) (i : ℕ) :
    MakeSwitch.ball K x i ⊆ (↑(L.ball x i) : Set V) := by
  rintro z ⟨p, hp⟩
  apply L.ball_mono x hp
  clear hp
  induction p with
  | nil => exact L.center _ _
  | cons e _ ih =>
    rw [Walk.length_cons, add_comm]
    exact L.triangle (L.step_ball.mpr ⟨_, L.center _ 0, step _ _ e⟩) ih

end Chvatal.Strands
