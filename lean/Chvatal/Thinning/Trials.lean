import Chvatal.Thinning.Degree

/-!
# Independent trials with fixed tails

A specification is a pair consisting of a trial and its chosen head.
A set of specifications is admissible if it is contained in the graph
of a function, so it prescribes at most one outcome for each trial.
-/

noncomputable section

namespace Chvatal.Thinning

open Finset LocalLemma
open scoped Classical

variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]

/-- View the possible outcomes as edges, one edge index per trial and head. -/
def arcs (tail : J → V) : Frame (J × V) V where
  left e := tail e.1
  right e := e.2

def draw (u : J → V) : Finset (J × V) := univ.image fun j => (j, u j)

omit [Fintype V] in
@[simp] theorem mem_draw {u : J → V} {e : J × V} : e ∈ draw u ↔ u e.1 = e.2 := by
  rcases e with ⟨j, v⟩
  simp [draw]

def scope (W : Finset (J × V)) : Finset J := W.image Prod.fst

omit [Fintype J] [Fintype V] [DecidableEq V] in
@[simp] theorem mem_scope {W : Finset (J × V)} {j : J} :
    j ∈ scope W ↔ ∃ v, (j, v) ∈ W := by
  simp [scope]

omit [Fintype V] in
theorem prescribed_iff {W : Finset (J × V)} {u v : J → V} (h : W ⊆ draw v) :
    u ∈ prescribed (scope W) v ↔ W ⊆ draw u := by
  constructor
  · intro hu e he
    exact mem_draw.mpr ((hu e.1 (mem_image_of_mem _ he)).trans (mem_draw.mp (h he)))
  · intro hu j hj
    obtain ⟨y, hy⟩ := mem_scope.mp hj
    exact (mem_draw.mp (hu hy)).trans (mem_draw.mp (h hy)).symm

omit [Fintype V] in
/-- Count distinct trials, retaining their multiplicities when endpoints repeat. -/
theorem count_draw (u : J → V) (E : Finset (J × V)) :
    (draw u ∩ E).card = (univ.filter fun j => (j, u j) ∈ E).card := by
  have he : draw u ∩ E =
      (univ.filter fun j => (j, u j) ∈ E).image (fun j => (j, u j)) := by
    ext e
    rcases e with ⟨j, v⟩
    simp
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h⟩
  rw [he, card_image_of_injective]
  exact fun i j h => (Prod.mk.inj h).1

variable (D : ProductLaw (fun _ : J => V))

def weight (e : J × V) : ℝ := 2 * D.mass e.1 e.2

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem weight_nonneg (e : J × V) : 0 ≤ weight D e :=
  mul_nonneg (by norm_num) (D.nonneg _ _)

omit [Fintype J] in
theorem weight_trial (j : J) :
    ∑ e ∈ univ.image (fun v : V => (j, v)), weight D e = 2 := by
  rw [sum_image (Function.Injective.injOn (fun a b h => (Prod.mk.inj h).2))]
  simp [weight, ← mul_sum, D.total]

theorem weight_eq_doubled {W : Finset (J × V)} {u : J → V} (h : W ⊆ draw u) :
    wt (weight D) W = D.doubled (scope W) u := by
  have hi : Set.InjOn (Prod.fst : J × V → J) (↑W : Set (J × V)) := by
    intro e he f hf h₁
    exact Prod.ext h₁ (((mem_draw.mp (h he)).symm.trans (congrArg u h₁)).trans
      (mem_draw.mp (h hf)))
  rw [ProductLaw.doubled, scope, prod_image hi]
  refine prod_congr rfl ?_
  intro e he
  rw [mem_draw.mp (h he)]
  rfl

/-- The expected number of chosen edges whose specifications lie in E. -/
def expected (E : Finset (J × V)) : ℝ := ∑ e ∈ E, D.mass e.1 e.2

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem weight_eq_twice (E : Finset (J × V)) :
    ∑ e ∈ E, weight D e = 2 * expected D E := by
  rw [expected, mul_sum]
  rfl

variable (tail : J → V) {d : ℝ} {M : ℕ}

def Bad (d : ℝ) (M : ℕ) (W : Finset (J × V)) : Prop :=
  (∃ u, W ⊆ draw u) ∧ ((arcs tail).Star d W ∨ (arcs tail).Dense M W)

private theorem test_nonempty (hd : 1 ≤ d) {W : Finset (J × V)}
    (h : Bad tail d M W) : (scope W).Nonempty := by
  have hn : W.Nonempty := by
    apply card_pos.mp
    rcases h.2 with ⟨h, _⟩ | ⟨X, _, _, _, h, _⟩
    · have hpos : (0 : ℝ) < W.card := by linarith
      exact_mod_cast hpos
    · omega
  exact hn.image _

private theorem load_bound (hd : 1 ≤ d)
    (hi : ∀ v, ∑ e ∈ (arcs tail).incident v, weight D e ≤ 2 * d)
    (hsmall : ∀ X : Finset V, X.card ≤ M →
      price d * ∑ e ∈ (arcs tail).inside X, weight D e ≤ X.card)
    (j : J) (s : Finset (Finset (J × V)))
    (hs : ∀ W ∈ s, Bad tail d M W ∧ j ∈ scope W) :
    ∑ W ∈ s, wt (weight D) W ≤ 1 / 4 := by
  let F := arcs tail
  let t := s.filter (F.Star d)
  let u := s.filter (F.Dense M)
  have ht : ∑ W ∈ t, wt (weight D) W ≤ 1 / 8 := by
    refine F.star_weight (weight_nonneg D) hd hi _ (weight_trial D j).le t ?_
    intro W h
    obtain ⟨hW, hstar⟩ := mem_filter.mp h
    obtain ⟨v, hv⟩ := mem_scope.mp (hs W hW).2
    exact ⟨hstar, (j, v), mem_image_of_mem _ (mem_univ v), hv⟩
  have hu : ∑ W ∈ u, wt (weight D) W ≤ 1 / 8 := by
    refine F.dense_weight (weight_nonneg D) hd hi hsmall (tail j) u ?_
    intro W h
    obtain ⟨hW, hdense⟩ := mem_filter.mp h
    obtain ⟨v, hv⟩ := mem_scope.mp (hs W hW).2
    exact ⟨hdense, (j, v), hv, rfl⟩
  have hsub : s ⊆ t ∪ u := by
    intro W h
    exact mem_union.mpr ((hs W h).1.2.imp
      (fun h' => mem_filter.mpr ⟨h, h'⟩) (fun h' => mem_filter.mpr ⟨h, h'⟩))
  have hw (W) := wt_nonneg (weight_nonneg D) W
  have h₁ := sum_le_sum_of_subset_of_nonneg (f := wt (weight D)) hsub (fun W _ _ => hw W)
  have h₂ := sum_union_inter (s₁ := t) (s₂ := u) (f := wt (weight D))
  have h₃ : 0 ≤ ∑ W ∈ t ∩ u, wt (weight D) W := sum_nonneg fun W _ => hw W
  linarith

/-- Exclude all the star and dense specifications simultaneously. -/
theorem avoid_bad (hd : 1 ≤ d)
    (hi : ∀ v, ∑ e ∈ (arcs tail).incident v, weight D e ≤ 2 * d)
    (hsmall : ∀ X : Finset V, X.card ≤ M →
      price d * ∑ e ∈ (arcs tail).inside X, weight D e ≤ X.card) :
    ∃ u : J → V, (∀ j, 0 < D.mass j (u j)) ∧ ∀ W ⊆ draw u, ¬ Bad tail d M W := by
  let I := {W // Bad tail d M W}
  let sc : I → Finset J := fun i => scope i.val
  have hex (i : I) := i.property.1
  choose v hv using hex
  have hn (i : I) : (sc i).Nonempty := test_nonempty tail hd i.property
  have hl (j : J) : load sc (fun i => D.doubled (sc i) (v i)) j ≤ 1 / 4 := by
    let s := (testsAt sc j).image Subtype.val
    have hs : ∀ W ∈ s, Bad tail d M W ∧ j ∈ scope W := by
      intro W h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact ⟨i.property, (mem_filter.mp hi).2⟩
    refine le_trans ?_ (load_bound D tail hd hi hsmall j s hs)
    refine sum_le_of_injection (wt_nonneg (weight_nonneg D)) Subtype.val
      (fun i hi => mem_image_of_mem _ hi) Subtype.val_injective.injOn ?_
    exact fun i _ => (weight_eq_doubled D (hv i)).symm.le
  obtain ⟨u, hu, hp⟩ := D.supported_outcome (D.avoid_specifications sc v hn hl)
  refine ⟨u, hp, ?_⟩
  intro W hW hbad
  let i : I := ⟨W, hbad⟩
  exact hu i (mem_univ _) ((prescribed_iff (hv i)).mpr hW)

end Chvatal.Thinning
