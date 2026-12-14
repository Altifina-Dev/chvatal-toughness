import Chvatal.Thinning.Selection
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Choosing arcs to up to three specified vertex sets

Index each trial by its tail, desired vertex set and repetition number.
There are at most three times the repetition count possible trials for
each ordered pair of adjacent vertices. For internal arcs we count both
orientations of each edge in the induced graph.
-/

noncomputable section

namespace Chvatal.Thinning

open Finset SimpleGraph LocalLemma
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

abbrev Trial (V I : Type*) (g : ℕ) := V × I × Fin g

variable (G : SimpleGraph V) (R : I → Set V)

/-- The eligible heads for one tail and one target set. -/
def eligible (x : V) (i : I) := R i ∩ G.neighborSet x

def uniformHeads (g : ℕ) (h : ∀ x i, 0 < (eligible G R x i).ncard) :
    ProductLaw (fun _ : Trial V I g => V) where
  mass j v := if v ∈ eligible G R j.1 j.2.1 then 1 / (eligible G R j.1 j.2.1).ncard else 0
  nonneg _ _ := by split <;> positivity
  total j := by
    let S := eligible G R j.1 j.2.1
    have hp : (0 : ℝ) < S.ncard := by exact_mod_cast h j.1 j.2.1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he : (univ.filter fun v => v ∈ S).card = S.ncard := by
      rw [← Set.ncard_coe_finset]
      simp
    rw [he]
    change (S.ncard : ℝ) * (1 / S.ncard) = 1
    field_simp

variable {G R} {g f M : ℕ} {β : ℝ}

omit [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem eligible_of_pos {h : ∀ x i, 0 < (eligible G R x i).ncard}
    {j : Trial V I g} {v : V} (hp : 0 < (uniformHeads G R g h).mass j v) :
    v ∈ R j.2.1 ∧ G.Adj j.1 v := by
  by_contra hn
  have he : v ∉ eligible G R j.1 j.2.1 := hn
  simp [uniformHeads, he] at hp

private theorem projected_bound {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hI : Fintype.card I ≤ 3) (hp : 0 < β * (f : ℝ))
    (hl : ∀ x i, β * (f : ℝ) ≤ (eligible G R x i).ncard)
    (E : Finset (Trial V I g × V)) (P : Finset (V × V))
    (hc : ∀ e ∈ E, G.Adj e.1.1 e.2 → (e.1.1, e.2) ∈ P) :
    expected (uniformHeads G R g h) E ≤ P.card * (3 * g * (1 / (β * f))) := by
  let D := uniformHeads G R g h
  let w := fun e : Trial V I g × V => D.mass e.1 e.2
  let A := E.filter fun e => G.Adj e.1.1 e.2
  let C := fun p : V × V => univ.image fun z : I × Fin g => ((p.1, z), p.2)
  have he : expected D E = ∑ e ∈ A, w e := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro e he he'
    by_contra hn
    have hpos : 0 < D.mass e.1 e.2 := lt_of_le_of_ne (D.nonneg _ _) (Ne.symm hn)
    exact he' (mem_filter.mpr ⟨he, (eligible_of_pos hpos).2⟩)
  have hw (e : Trial V I g × V) : w e ≤ 1 / (β * f) := by
    unfold w D uniformHeads
    dsimp
    split
    · exact one_div_le_one_div_of_le hp (hl _ _)
    · exact (one_div_pos.mpr hp).le
  have hh : ∀ e ∈ A, ∃ p ∈ P, e ∈ C p := by
    intro e he
    obtain ⟨he, ha⟩ := mem_filter.mp he
    exact ⟨_, hc e he ha, mem_image.mpr ⟨e.1.2, mem_univ _, rfl⟩⟩
  have hb (p : V × V) : ∑ e ∈ C p, w e ≤ 3 * g * (1 / (β * f)) := by
    have hcard : (C p).card ≤ 3 * g := by
      refine card_image_le.trans ?_
      simpa using Nat.mul_le_mul_right g hI
    refine ((C p).sum_le_card_nsmul _ _ (fun e _ => hw e)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (one_div_pos.mpr hp).le
  rw [he]
  refine (sum_covered C (fun _ => D.nonneg _ _) hh).trans ?_
  simpa [nsmul_eq_mul] using P.sum_le_card_nsmul _ _ (fun p _ => hb p)

private theorem degree_estimate {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hI : Fintype.card I ≤ 3) (hp : 0 < β * (f : ℝ))
    (hl : ∀ x i, β * (f : ℝ) ≤ (eligible G R x i).ncard)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ f) (v : V) :
    expected (uniformHeads G R g h) ((arcs Prod.fst).incident v) ≤ 6 * g / β := by
  let S := (G.neighborSet v).toFinite.toFinset
  let P := S.image (fun y => (v, y)) ∪ S.image (fun y => (y, v))
  have hmem (x) : x ∈ S ↔ G.Adj v x := by simp [S]
  have hs : S.card ≤ f := by
    exact (Set.ncard_eq_toFinset_card _ (G.neighborSet v).toFinite).symm.le.trans (hdeg v)
  have hc : P.card ≤ 2 * f := by
    rw [two_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans hs))
  refine (projected_bound hI hp hl _ P ?_).trans ?_
  · intro e he ha
    rcases (arcs Prod.fst).mem_incident.mp he with he | he
    · change e.1.1 = v at he
      subst v
      exact mem_union_left _ (mem_image_of_mem _ ((hmem _).mpr ha))
    · change e.2 = v at he
      subst v
      exact mem_union_right _ (mem_image_of_mem _ ((hmem _).mpr ha.symm))
  · have hb : β ≠ 0 := left_ne_zero_of_mul hp.ne'
    have hf : (f : ℝ) ≠ 0 := right_ne_zero_of_mul hp.ne'
    calc
      _ ≤ (2 * (f : ℝ)) * (3 * g * (1 / (β * f))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by field_simp; ring

private theorem internal_estimate {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hI : Fintype.card I ≤ 3) (hp : 0 < β * (f : ℝ))
    (hl : ∀ x i, β * (f : ℝ) ≤ (eligible G R x i).ncard)
    (X : Finset V) :
    expected (uniformHeads G R g h) ((arcs Prod.fst).inside X) ≤
      (6 * g / (β * f)) * (G.induce (↑X : Set V)).edgeSet.ncard := by
  let H := G.induce (↑X : Set V)
  let P := univ.image fun d : H.Dart => (d.fst.val, d.snd.val)
  have hc : P.card ≤ 2 * H.edgeSet.ncard := by
    refine card_image_le.trans ?_
    rw [card_univ, H.dart_card_eq_twice_card_edges, H.edgeFinset_card, Set.fintypeCard_eq_ncard]
  refine (projected_bound hI hp hl _ P ?_).trans ?_
  · intro e he ha
    obtain ⟨hx, hy⟩ := (arcs Prod.fst).mem_inside.mp he
    let d : H.Dart := ⟨(⟨e.1.1, hx⟩, ⟨e.2, hy⟩), ha⟩
    exact mem_image.mpr ⟨d, mem_univ _, rfl⟩
  · calc
      _ ≤ (2 * (H.edgeSet.ncard : ℝ)) * (3 * g * (1 / (β * f))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by change _ = _ * (H.edgeSet.ncard : ℝ); ring

/-- The selected arcs, with the original trial labels and both bounds. -/
def Selected (G : SimpleGraph V) (R : I → Set V) (g M : ℕ) (u : Trial V I g → V)
    (degreeBound densityBound : ℝ) : Prop :=
  (∀ j, u j ∈ R j.2.1 ∧ G.Adj j.1 (u j)) ∧
  (∀ v, ((univ.filter fun j => j.1 = v ∨ u j = v).card : ℝ) ≤ degreeBound) ∧
  (∀ X : Finset V, X.card ≤ M →
    ((univ.filter fun j => j.1 ∈ X ∧ u j ∈ X).card : ℝ) ≤ densityBound * X.card)

/-- The finite estimate in Lemma 2.7. Its constants do not depend on M. -/
theorem thin_neighbors (hI : Fintype.card I ≤ 3) (hb : 0 < β) (hf : 0 < f)
    (hd : 1 ≤ 6 * (g : ℝ) / β) {γ : ℝ}
    (hγ : (6 * g / β) * γ ≤ threshold (6 * g / β))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ f)
    (hl : ∀ x i, β * (f : ℝ) ≤ (R i ∩ G.neighborSet x).ncard)
    (hsmall : ∀ X : Finset V, X.card ≤ M →
      ((G.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    ∃ u : Trial V I g → V, Selected G R g M u (100 * (6 * g / β)) 2 := by
  have hp : 0 < β * (f : ℝ) := by positivity
  have h (x i) : 0 < (eligible G R x i).ncard := by
    exact_mod_cast hp.trans_le (hl x i)
  let D := uniformHeads G R g h
  have he (X : Finset V) (hx : X.card ≤ M) :
      expected D ((arcs Prod.fst).inside X) ≤ threshold (6 * g / β) * X.card := by
    refine (internal_estimate (h := h) hI hp hl X).trans ?_
    calc
      _ ≤ (6 * g / (β * f)) * (γ * f * X.card) :=
        mul_le_mul_of_nonneg_left (hsmall X hx) (by positivity)
      _ = (6 * g / β) * γ * X.card := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hγ (by positivity)
  obtain ⟨u, hu, hd', he'⟩ :=
    trials D Prod.fst hd (degree_estimate (h := h) hI hp hl hdeg) he
  refine ⟨u, fun j => eligible_of_pos (hu j), hd', ?_⟩
  intro X hx
  exact_mod_cast he' X hx

end Chvatal.Thinning
