import Chvatal.LocalHall.CountEnds
import Chvatal.LocalHall.OpeningScale

/-!
# Simultaneously meeting the balls and respecting the tests

Use one independent coin per vertex. A test reads the coins at its
vertices and their neighbors. It bounds all incidences added by
deleting edges outside the matching. A ball only needs to contain
a selected vertex when its size reaches the chosen radius.
-/

noncomputable section

namespace Chvatal.LocalHall

open Finset Covers Strands Join.Sample LocalLemma
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u r : ℕ} {p : ℝ} {tests : Finset (Finset V)}

def coords (G : SimpleGraph V) (r : ℕ) (tests : Finset (Finset V)) :
    V ⊕ ↥tests → Finset V :=
  Sum.elim (fun v => ball G v r) (fun X => enlarge G X.val)

def failure (G : SimpleGraph V) (u r : ℕ) (p : ℝ) (tests : Finset (Finset V)) :
    V ⊕ ↥tests → Set (V → Bool) :=
  Sum.elim (fun v => {z | r ≤ (ball G v r).card ∧ selected (ball G v r) z = ∅})
    (fun X => ordinaryBad p (enlarge G X.val) (4*u) true)

theorem coords_bound (sc : OpeningScale u r p) (h : Linear G)
    (ht : ∀ X ∈ tests, X.card ≤ u) (i : V ⊕ ↥tests) : (coords G r tests i).card ≤ 4*u := by
  rcases i with v | X
  · exact (ball_bound h v r).trans (by have := sc.radius; omega)
  · exact (enlarge_size h X.val).trans (Nat.mul_le_mul_left _ (ht _ X.property))

theorem coords_incidence (sc : OpeningScale u r p) (h : Linear G)
    (ht : ∀ x, #{X ∈ tests | x ∈ X} ≤ u^2) (v : V) :
    (testsAt (coords G r tests) v).card ≤ 5*u^2 := by
  let A (x) := univ.filter (fun X : tests => x ∈ X.val)
  have hc (x) : (A x).card ≤ u^2 := by
    refine le_trans ?_ (ht x)
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro X hX
    exact mem_filter.mpr ⟨X.property,(mem_filter.mp hX).2⟩
  let B := ball G v r
  let C := (ball G v 1).biUnion A
  have hh : testsAt (coords G r tests) v ⊆ B.disjSum C := by
    intro i hi
    have hv := (mem_filter.mp hi).2
    rcases i with y | X
    · exact inl_mem_disjSum.mpr (mem_ball.mpr (mem_ball.mp hv).symm)
    · obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hv
      exact inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨y,mem_ball.mpr (mem_ball.mp hy').symm,
        mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
  have hC : C.card ≤ 4*u^2 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => hc x)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ball_bound h v 1)
  have hB : B.card ≤ u^2 := by
    refine (ball_bound h v r).trans ?_
    have := sc.radius
    have hs := sc.small
    have hx : ⌈Real.sqrt u⌉₊ ≤ u := by
      have hh : 1 ≤ (u : ℝ) := by exact_mod_cast sc.large
      exact Nat.ceil_le.mpr ((Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) u
    omega
  refine (card_le_card hh).trans ?_
  rw [card_disjSum]
  omega

theorem coords_neighbors (sc : OpeningScale u r p) (h : Linear G)
    (ht : ∀ X ∈ tests, X.card ≤ u) (ht' : ∀ x, #{X ∈ tests | x ∈ X} ≤ u^2)
    (i : V ⊕ ↥tests) : (LocalLemma.neighbors (coords G r tests) i).card ≤ 20 * u^3 := by
  let f := coords G r tests
  have hsub : LocalLemma.neighbors f i ⊆ (f i).biUnion (testsAt f) := by
    intro j hj
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (mem_neighbors.mp hj).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _, hx'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_sum (fun v _ => coords_incidence sc h ht' v)).trans ?_))
  rw [sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (coords_bound sc h ht i)).trans_eq (by ring)

theorem opening_draw (sc : OpeningScale u r p) (h : Linear G)
    (ht : ∀ X ∈ tests, X.card ≤ u) (ht' : ∀ x, #{X ∈ tests | x ∈ X} ≤ u^2) :
    ∃ S : Finset V, (∀ x, r ≤ (ball G x r).card → (ball G x r ∩ S).Nonempty) ∧
      ∀ X ∈ tests, ((enlarge G X ∩ S).card : ℝ) ≤ 2*p*((4*u : ℕ) : ℝ) := by
  let D := coins V sc.positive sc.prob
  let bad := failure G u r p tests
  have dep (i) : Depends (bad i) (coords G r tests i) := by
    rcases i with v | X
    · intro z w he
      simp only [bad,failure,Sum.elim_inl,Set.mem_ofPred, selected_eq (ball G v r) he]
    · exact ordinary_depends (p := p) (enlarge G X.val) (4*u) true
  have bound (i) :
      D.law.prob (bad i) ≤ 1 / (Real.exp 1 * (((20 * u^3 : ℕ) : ℝ) + 1)) := by
    rcases i with v | X
    · let B := ball G v r
      by_cases hl : r ≤ B.card
      · have hh := D.lower_half (toss B) (fun _ _ => by unfold toss; split <;> norm_num)
          (fun _ _ => by unfold toss; split <;> norm_num)
        rw [show D.mean (toss B) = p * B.card from mean sc.positive sc.prob B] at hh
        refine (D.law.mono ?_).trans (hh.trans ((Real.exp_le_exp.mpr ?_).trans sc.hit))
        · intro z hz
          change (∑ x, toss B x (z x)) ≤ _
          have he : selected B z = ∅ := hz.2
          rw [total,he,card_empty,Nat.cast_zero]
          have := sc.positive
          positivity
        · linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) sc.positive.le]
      · have he : bad (.inl v) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hl hz.1
        rw [he,Law.empty]
        positivity
    · exact (ordinary_bound sc.positive sc.prob _ (4*u)
        ((enlarge_size h X.val).trans (Nat.mul_le_mul_left _ (ht _ X.property))) true).trans sc.count
  obtain ⟨z,hz⟩ := D.law.nonempty_of_pos
    (D.symmetric_localLemma dep (coords_neighbors sc h ht ht') bound)
  refine ⟨selected univ z,?_,?_⟩
  · intro x hx
    rw [selected_inter,nonempty_iff_ne_empty]
    exact fun he => hz (.inl x) (mem_univ _) ⟨hx,he⟩
  · intro X hX
    rw [selected_inter]
    exact le_of_not_gt (hz (.inr ⟨X,hX⟩) (mem_univ _))

end Chvatal.LocalHall
