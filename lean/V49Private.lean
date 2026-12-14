import Chvatal.Cells.Private
import Chvatal.LocalHall.Pivots
import V49Roots

/- Chvatal.V49.Private.Numbers -/
section

/-!
# Numerical constants for the sparse-root trees

A left copy in the bipartite graph has weight one and a right copy
has weight 1.11. The resulting volume growth factor is at most 1.1101
times g. The undirected graph on the original vertices is used only
for the shorter tree depth.
-/

namespace Chvatal.V49.Private

open Arcs Chvatal.Cells

noncomputable section

def base : ℝ := 1410000000000000
def step : ℝ := 2.23 * g + 1
def growth : ℝ := 1.1101 * g
def radius (s : ℕ) := ⌊2.132 * ell g s⌋₊
def depth (s : ℕ) := ⌊0.0055 * ell g s⌋₊

lemma step_bound : step ≤ (g : ℝ) ^ (1.0215 : ℝ) := by
  have hh : (2.231 : ℝ) ≤ (g : ℝ) ^ (3/140 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (140 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g),
      show (3/140 : ℝ) * ↑(140 : ℕ) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast]
    norm_num [g]
  have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg g)
  refine le_trans (b := (g : ℝ) ^ (1 + 3/140 : ℝ)) ?_
    (Real.rpow_le_rpow_of_exponent_le (by norm_num [g]) (by norm_num))
  rw [Real.rpow_add (by norm_num [g]),Real.rpow_one]
  exact le_trans (by norm_num [step,g]) h

lemma growth_bound : growth ≤ (g : ℝ) ^ (1.0028 : ℝ) := by
  have hh : (1.2325 : ℝ) ≤ (g : ℝ) ^ (1/179 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (179 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g),
      show (1/179 : ℝ) * ↑(179 : ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num [g]
  have h : (1.1101 : ℝ) ≤ (g : ℝ) ^ (0.0028 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g)]
    exact le_trans (by norm_num) (hh.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num [g]) (by norm_num)))
  rw [show (1.0028 : ℝ) = 0.0028 + 1 by norm_num,
    Real.rpow_add (by norm_num [g]),Real.rpow_one]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

lemma base_bound : (g : ℝ) ^ (0.92929 : ℝ) ≤ base := by
  have hh : (14.2 : ℝ) ≤ (g : ℝ) ^ (7/99 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (99 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g),
      show (7/99 : ℝ) * ↑(99 : ℕ) = ↑(7 : ℕ) by norm_num,Real.rpow_natCast]
    norm_num [g]
  have he := mul_le_mul_of_nonneg_left hh
    (Real.rpow_nonneg (Nat.cast_nonneg g) (0.92929 : ℝ))
  rw [← Real.rpow_add (by norm_num [g])] at he
  have hu := he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num [g])
    (show (0.92929 : ℝ) + 7/99 ≤ 1 by norm_num))
  rw [Real.rpow_one] at hu
  unfold base
  linarith only [hu,show (g : ℝ) = 20000000000000000 by norm_num [g]]

lemma binary_bound : (g : ℝ) ^ (0.0184 : ℝ) ≤ 2 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num [g])
    (show (0.0184 : ℝ) ≤ 3/163 by norm_num)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (163 : ℕ) ≠ 0) (by norm_num)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g),
    show (3/163 : ℝ) * ↑(163 : ℕ) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast]
  norm_num [g]

lemma spare : (4 : ℝ) ≤ (g : ℝ) ^ (0.1 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g),
    show (0.1 : ℝ) * ↑(10 : ℕ) = 1 by norm_num,Real.rpow_one]
  norm_num [g]

end

end Chvatal.V49.Private

end

/- Chvatal.V49.Private.Copies -/
section

/-!
# Weighted growth in the bipartite graph

The two copies of a vertex have different degree bounds. Give a
right copy weight 1.11. The total weight of the closed neighborhood
of either copy is at most the growth factor times its weight.
-/

namespace Chvatal.V49.Private

open Finset Arcs Chvatal.Cells
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype E] (tail head : E → V)

def outgoing (x : V) := univ.filter fun e ↦ tail e = x
def incoming (x : V) := univ.filter fun e ↦ head e = x

def left (e : E) : V ⊕ V := .inl (tail e)
def right (e : E) : V ⊕ V := .inr (head e)
def project : V ⊕ V → V := Sum.elim id id

def neighbors : V ⊕ V → Finset (V ⊕ V)
  | .inl x => insert (.inl x) ((outgoing tail x).image (right head))
  | .inr x => insert (.inr x) ((incoming head x).image (left tail))

lemma mem_neighbors (x y : V ⊕ V) :
    y ∈ neighbors tail head x ↔ y = x ∨
      ∃ e, (left tail e = x ∧ right head e = y) ∨ (right head e = x ∧ left tail e = y) := by
  cases x <;> cases y <;> simp [neighbors,outgoing,incoming,left,right]

def copies : Access (V ⊕ V) where
  step := neighbors tail head
  refl x := (mem_neighbors tail head x x).mpr (.inl rfl)
  symm x y h := by
    rw [mem_neighbors] at h ⊢
    rcases h with rfl | ⟨e,h|h⟩
    · exact .inl rfl
    · exact .inr ⟨e,.inr h.symm⟩
    · exact .inr ⟨e,.inl h.symm⟩

lemma copy_step (e : E) : right head e ∈ (copies tail head).step (left tail e) :=
  (mem_neighbors _ _ _ _).mpr (.inr ⟨e,.inl ⟨rfl,rfl⟩⟩)

def mass : V ⊕ V → ℝ
  | .inl _ => 1
  | .inr _ => 1.11

lemma local_mass
    (ho : ∀ x, (outgoing tail x).card ≤ g)
    (hi : ∀ x, ((incoming head x).card : ℝ) ≤ 1.23 * g) (x : V ⊕ V) :
    (∑ y ∈ (copies tail head).step x, mass y) ≤ mass x * growth := by
  cases x with
  | inl x =>
    let S := (outgoing tail x).image (right head)
    have hs : Sum.inl x ∉ S := by simp [S,right]
    have hm (y) (hy : y ∈ S) : mass y = 1.11 := by
      obtain ⟨e,_,rfl⟩ := mem_image.mp hy
      rfl
    change (∑ y ∈ insert (Sum.inl x) S, mass y) ≤ 1 * growth
    rw [sum_insert hs,sum_congr rfl hm,sum_const,nsmul_eq_mul]
    have hh : (S.card : ℝ) ≤ g := Nat.cast_le.mpr (card_image_le.trans (ho x))
    norm_num [mass,growth,g]
    linarith only [hh,show (g : ℝ) = 20000000000000000 by norm_num [g]]
  | inr x =>
    let S := (incoming head x).image (left tail)
    have hs : Sum.inr x ∉ S := by simp [S,left]
    have hm (y) (hy : y ∈ S) : mass y = 1 := by
      obtain ⟨e,_,rfl⟩ := mem_image.mp hy
      rfl
    change (∑ y ∈ insert (Sum.inr x) S, mass y) ≤ 1.11 * growth
    rw [sum_insert hs,sum_congr rfl hm,sum_const,nsmul_eq_mul]
    have hh : (S.card : ℝ) ≤ 1.23 * g := (Nat.cast_le.mpr card_image_le).trans (hi x)
    norm_num [mass,growth,g]
    linarith only [hh,show (g : ℝ) = 20000000000000000 by norm_num [g]]

theorem copy_volume
    (ho : ∀ x, (outgoing tail x).card ≤ g)
    (hi : ∀ x, ((incoming head x).card : ℝ) ≤ 1.23 * g) (x : V ⊕ V) (n : ℕ) :
    (((copies tail head).ball x n).card : ℝ) ≤ 2 * growth ^ n := by
  let K := copies tail head
  have hp : 0 ≤ growth := by norm_num [growth,g]
  have h (x : V ⊕ V) (n : ℕ) : ((K.ball x n).card : ℝ) ≤ mass x * growth ^ n := by
    induction n generalizing x with
    | zero => cases x <;> norm_num [Access.ball,mass]
    | succ n ih =>
      have he : K.ball x (n+1) = (K.step x).biUnion fun y ↦ K.ball y n := by
        rw [add_comm,K.add]
        ext y
        simp [Access.ball]
      rw [he]
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum (fun y _ ↦ ih y)).trans ?_
      rw [← sum_mul,pow_succ',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (local_mass tail head ho hi x) (pow_nonneg hp _)
  exact (h x n).trans (mul_le_mul_of_nonneg_right
    (by cases x <;> norm_num [mass]) (pow_nonneg hp _))

end

end Chvatal.V49.Private

end

/- Chvatal.V49.Private.Scale -/
section

/-! # The two radii and the local Hall bound -/

namespace Chvatal.V49.Private

open Arcs Chvatal.Cells Quant

noncomputable section

variable {s : ℕ}

private lemma lower (a n : ℕ) (hn : n ≠ 0) : a ≤ a^n := Nat.le_self_pow hn a

lemma one_le (hs : t^60000 ≤ s) : 1 ≤ s :=
  (by decide : 1 ≤ t).trans ((lower t 60000 (by decide)).trans hs)

lemma log_large (hs : t^60000 ≤ s) : 60000 ≤ ell g s := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num [g] : 1 < (g : ℝ))).mp
  rw [ell_power (by decide) (one_le hs),show (60000 : ℝ) = ↑(60000 : ℕ) by norm_num,
    Real.rpow_natCast]
  have h (a b n : ℕ) (h : a ≤ b) : a^n ≤ b^n := Nat.pow_le_pow_left h n
  exact_mod_cast (h g t 60000 (by decide)).trans hs

lemma volume (hs : t^60000 ≤ s) :
    4 * growth ^ radius s * step ^ depth s ≤ (s : ℝ) ^ (2.1436 : ℝ) := by
  have hp : 0 < (g : ℝ) := by norm_num [g]
  have hr : (radius s : ℝ) ≤ 2.132 * ell g s := Nat.floor_le (by linarith only [log_large hs])
  have ha : (depth s : ℝ) ≤ 0.0055 * ell g s := Nat.floor_le (by linarith only [log_large hs])
  have h₁ := pow_le_pow_left₀ (by norm_num [growth,g]) growth_bound (radius s)
  have h₂ := pow_le_pow_left₀ (by norm_num [step,g]) step_bound (depth s)
  refine (mul_le_mul (mul_le_mul spare h₁ (by unfold growth; positivity) (by positivity))
    h₂ (by unfold step; positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp,← ell_power (by decide : 1 < g) (one_le hs),
    ← Real.rpow_mul hp.le]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num [g])
    (by linarith only [hr,ha,log_large hs])

lemma near_cost (hs : t^60000 ≤ s) :
    2 * (s : ℝ) ^ (1.9754 : ℝ) * step ^ depth s < base ^ (radius s - 1) := by
  have hp : 0 < (g : ℝ) := by norm_num [g]
  have hr : 2.132 * ell g s < (radius s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr' : 1 ≤ radius s := Nat.le_floor (by push_cast; linarith only [log_large hs])
  have ha : (depth s : ℝ) ≤ 0.0055 * ell g s := Nat.floor_le (by linarith only [log_large hs])
  have h₁ := pow_le_pow_left₀ (by norm_num [step,g]) step_bound (depth s)
  have h₂ := pow_le_pow_left₀ (by positivity) base_bound (radius s - 1)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right
    ((by norm_num : (2 : ℝ) ≤ 4).trans spare) (by positivity)) h₁
    (by unfold step; positivity) (by positivity)) ?_
  refine lt_of_lt_of_le ?_ h₂
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← ell_power (by decide : 1 < g) (one_le hs),← Real.rpow_mul hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num [g])
  rw [Nat.cast_sub hr',Nat.cast_one]
  linarith only [hr,ha,log_large hs]

lemma leaf_cost (hs : t^60000 ≤ s) :
    (s : ℝ) ^ (0.0001008 : ℝ) ≤ ((2 ^ depth s : ℕ) : ℝ) := by
  have ha : 0.0055 * ell g s < (depth s : ℝ) + 1 := Nat.lt_floor_add_one _
  push_cast
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) binary_bound (depth s))
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g),
    ← ell_power (by decide : 1 < g) (one_le hs),← Real.rpow_mul (Nat.cast_nonneg g)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num [g]) (by linarith only [ha,log_large hs])

end

end Chvatal.V49.Private

end

/- Chvatal.V49.Private.Tests -/
section

/-!
# The tests on the possible roots

Project a bipartite ball to the original graph and enlarge it by
the tree depth. Reversing the two walks gives the incidence bound,
with both copies allowed at the intermediate vertex.
-/

namespace Chvatal.V49.Private

open Finset Arcs Chvatal.Cells Quant
open scoped Classical

noncomputable section

variable {V : Type*} (K : Access (V ⊕ V)) (M : Access V) {s : ℕ}

def test (s : ℕ) (x : V ⊕ V) :=
  (K.ball x (radius s)).biUnion fun y ↦ M.ball (project y) (depth s)

private lemma union_bound {A B : Type*} [DecidableEq B] {D : Finset A} {T : A → Finset B}
    {a b : ℝ} (hd : (D.card : ℝ) ≤ a) (hb : 0 ≤ b) (ht : ∀ i, ((T i).card : ℝ) ≤ b) :
    ((D.biUnion T).card : ℝ) ≤ a * b := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun i _ ↦ ht i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hd hb

lemma test_size (hs : t^60000 ≤ s)
    (hk : ∀ x, ((K.ball x (radius s)).card : ℝ) ≤ 2 * growth ^ radius s)
    (hm : ∀ v, ((M.step v).card : ℝ) ≤ step) (x : V ⊕ V) :
    ((test K M s x).card : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ) := by
  have hp : 0 ≤ step := by unfold step; positivity
  have hh : ((K.ball x (radius s)).card : ℝ) ≤ 4 * growth ^ radius s :=
    (hk x).trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold growth; positivity))
  exact (union_bound hh (pow_nonneg hp (depth s))
    (fun y ↦ M.volume hp hm (project y) (depth s))).trans (volume hs)

lemma test_incidence [Fintype V] (hs : t^60000 ≤ s)
    (hk : ∀ x, ((K.ball x (radius s)).card : ℝ) ≤ 2 * growth ^ radius s)
    (hm : ∀ v, ((M.step v).card : ℝ) ≤ step) (v : V) :
    (#{x | v ∈ test K M s x} : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ) := by
  let T (u : V) := K.ball (.inl u) (radius s) ∪ K.ball (.inr u) (radius s)
  have he : univ.filter (fun x ↦ v ∈ test K M s x) ⊆ (M.ball v (depth s)).biUnion T := by
    intro x hx
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨project y,M.symmetric hv,?_⟩
    cases y with
    | inl u => exact mem_union_left _ (K.symmetric hy)
    | inr u => exact mem_union_right _ (K.symmetric hy)
  have ht (u) : ((T u).card : ℝ) ≤ 4 * growth ^ radius s := by
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    linarith only [hk (.inl u),hk (.inr u)]
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  have h := union_bound (M.volume (by unfold step; positivity) hm v (depth s))
    (by unfold growth; positivity : 0 ≤ 4 * growth ^ radius s) ht
  rw [mul_comm (step ^ depth s)] at h
  exact h.trans (volume hs)

def parents (X Q : Set V) (s : ℕ) := M.near Q (depth s) ∩ X

lemma parent_count [Fintype V] {X Q : Set V} (hs : t^60000 ≤ s)
    (hm : ∀ v, ((M.step v).card : ℝ) ≤ step)
    (hroot : ∀ x, ((Q ∩ ↑(test K M s x)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ))
    (x : V ⊕ V) :
    (((Sum.inl '' parents M X Q s : Set (V ⊕ V)) ∩ ↑(K.ball x (radius s))).ncard : ℝ) <
      base ^ (radius s - 1) := by
  let W := (Q ∩ ↑(test K M s x)).toFinite.toFinset
  let T (q : V) := M.ball q (depth s)
  have hw : (W.card : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ) := by
    unfold W
    rw [← Set.ncard_eq_toFinset_card]
    exact hroot x
  have hsub : (Sum.inl '' parents M X Q s : Set (V ⊕ V)) ∩ ↑(K.ball x (radius s)) ⊆
      ↑((W.biUnion T).image (Sum.inl : V → V ⊕ V)) := by
    rintro _ ⟨⟨y,⟨⟨q,hq,hy⟩,_⟩,rfl⟩,hx⟩
    refine mem_image.mpr ⟨y,mem_biUnion.mpr ⟨q,?_,hy⟩,rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨hq,mem_biUnion.mpr ⟨.inl y,hx,M.symmetric hy⟩⟩
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hc
  have hp : 0 ≤ step := by unfold step; positivity
  refine lt_of_le_of_lt (Nat.cast_le.mpr (hc.trans card_image_le)) ?_
  exact lt_of_le_of_lt (union_bound hw (pow_nonneg hp (depth s))
    (fun q ↦ M.volume hp hm q (depth s))) (near_cost hs)

end

end Chvatal.V49.Private

end

/- Chvatal.V49.Private.Assignment -/
section

/-!
# Choosing two children at every possible parent

A sparse set of edges in a bipartite ball projects to a set of arcs
on no more vertices. The Hall assignment lands entirely in the right
copy. Forgetting the copy therefore preserves injectivity.
-/

namespace Chvatal.V49.Private

open Finset Arcs Chvatal.Cells Quant
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype E] {s : ℕ} (tail head : E → V)
    {K : Access (V ⊕ V)} {M : Access V} {X Q : Set V}

lemma sparse_copies (hs : t^60000 ≤ s)
    (hk : ∀ x, ((K.ball x (radius s)).card : ℝ) ≤ 2 * growth ^ radius s)
    (hsp : LocalHall.Density tail head (s ^ 100) 5) :
    LocalHall.Sparse (left tail) (right head) K.ball (radius s) 5 := by
  intro x S hx
  let T := S.image project
  have ht : T.card ≤ S.card := card_image_le
  have hv : T.card ≤ s ^ 100 := by
    have hh := (Nat.cast_le.mpr (ht.trans (card_le_card hx))).trans (hk x)
    have h₁ : 1 ≤ step ^ depth s := one_le_pow₀ (by norm_num [step,g])
    have h₂ : 2 * growth ^ radius s ≤ 4 * growth ^ radius s * step ^ depth s := by
      have hp : 0 ≤ growth ^ radius s := by unfold growth; positivity
      exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) hp)
        (le_mul_of_one_le_right (by positivity) h₁)
    have h₃ : (s : ℝ) ^ (2.1436 : ℝ) ≤ (s : ℝ) ^ (100 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le hs) (by norm_num)
    exact_mod_cast hh.trans (h₂.trans ((volume hs).trans h₃))
  have he : {e | left tail e ∈ S ∧ right head e ∈ S} ⊆ {e | tail e ∈ T ∧ head e ∈ T} :=
    fun e h ↦ ⟨mem_image_of_mem project h.1,mem_image_of_mem project h.2⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard he)).trans ((hsp T hv).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num)))

omit [Fintype E] in
lemma project_assignment (Y : Set V)
    (a : ↥(Sum.inl '' Y : Set (V ⊕ V)) × Fin 2 ↪ V ⊕ V)
    (ha : ∀ u, ∃ e, left tail e = u.1.val ∧ right head e = a u) :
    ∃ c : ↥Y × Fin 2 ↪ V, ∀ u, ∃ e, tail e = u.1.val ∧ head e = c u := by
  let f (z : ↥Y × Fin 2) : ↥(Sum.inl '' Y : Set (V ⊕ V)) × Fin 2 :=
    (⟨.inl z.1.val,Set.mem_image_of_mem Sum.inl z.1.property⟩,z.2)
  choose e he he' using fun z ↦ ha (f z)
  have hi : Function.Injective (fun z ↦ head (e z)) := by
    intro i j h
    have h' : a (f i) = a (f j) := by
      rw [← he',← he']
      exact congrArg Sum.inr h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (a.injective h')
    exact Prod.ext (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h₁))) h₂
  exact ⟨⟨_,hi⟩,fun z ↦ ⟨e z,Sum.inl.inj (he z),rfl⟩⟩

theorem assignment [Fintype V] (hs : t^60000 ≤ s)
    (hk : ∀ x, ((K.ball x (radius s)).card : ℝ) ≤ 2 * growth ^ radius s)
    (hm : ∀ v, ((M.step v).card : ℝ) ≤ step)
    (hedge : ∀ e, right head e ∈ K.step (left tail e))
    (hlist : ∀ v ∈ X, g ≤ {e | tail e = v}.ncard)
    (hsp : LocalHall.Density tail head (s ^ 100) 5)
    (hroot : ∀ x, ((Q ∩ ↑(test K M s x)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) :
    ∃ c : ↥(parents M X Q s) × Fin 2 ↪ V, ∀ u, ∃ e, tail e = u.1.val ∧ head e = c u := by
  let Y : Set (V ⊕ V) := Sum.inl '' parents M X Q s
  have hd : ∀ y ∈ Y, (g : ℝ) ≤ ({e | left tail e = y}.ncard : ℝ) := by
    rintro _ ⟨v,hv,rfl⟩
    exact Nat.cast_le.mpr ((hlist v hv.2).trans (Set.ncard_le_ncard
      (fun e h ↦ congrArg Sum.inl h)))
  obtain ⟨a,ha⟩ := Fast.hall_assign (p := 2) (left tail) (right head) Y K.ball
    (fun x ↦ K.center x 0) K.ball_mono
    (fun _ _ e he ↦ K.step_ball.mpr ⟨_,he,hedge e⟩)
    (fun _ _ e he ↦ K.step_ball.mpr ⟨_,he,K.symm _ _ (hedge e)⟩)
    hd (sparse_copies tail head hs hk hsp) (by norm_num) (by norm_num [base]) (by decide)
    (by norm_num [g]) (by norm_num [base,g]) (parent_count K M hs hm hroot)
  exact project_assignment tail head _ a ha

end

end Chvatal.V49.Private

end

/- Chvatal.V49.Private.Selected -/
section

/-!
# Viewing the thinned lists in the full graph

Only vertices of the induced graph have outgoing arcs. Each has
exactly g. Subtracting these arcs from its total number of incidences
gives the bound on the number of incoming arcs.
-/

namespace Chvatal.V49.Private

open Finset SimpleGraph Arcs Chvatal.Cells Thinning
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {X P : Set V} {F : SimpleGraph X} {s : ℕ}

abbrev Arc (X : Set V) := Trial ↥X Unit g
def source (X : Set V) (e : Arc X) := e.1.val
def dest (u : Arc X → X) (e : Arc X) := (u e).val

lemma out_count (X : Set V) (v : V) : (outgoing (source X) v).card ≤ g := by
  let j (e : Arc X) := e.2.2
  have hh : Set.InjOn j (↑(outgoing (source X) v) : Set (Arc X)) := by
    intro e he e' he' h
    have h₁ : source X e = v := (mem_filter.mp he).2
    have h₂ : source X e' = v := (mem_filter.mp he').2
    exact Prod.ext (Subtype.ext (h₁.trans h₂.symm)) (Prod.ext (Subsingleton.elim _ _) h)
  exact (card_le_card_of_injOn j (fun _ _ ↦ mem_univ _) hh).trans (by simp)

lemma enough (v : V) (hv : v ∈ X) : g ≤ {e | source X e = v}.ncard := by
  let j (a : Fin g) : Arc X := (⟨v,hv⟩,(),a)
  have hi : Function.Injective j := by
    intro a b he
    exact (Prod.mk.inj (Prod.mk.inj he).2).2
  have hs : Set.range j ⊆ {e | source X e = v} := by
    rintro _ ⟨a,rfl⟩
    rfl
  have hh := Set.ncard_le_ncard hs
  rw [Set.ncard_range_of_injective hi,Nat.card_fin] at hh
  exact hh

variable {u : Arc X → X}

def Chosen (F : SimpleGraph X) (P : Set V) (s : ℕ) (u : Arc X → X) :=
  Selected F (fun _ : Unit ↦ Subtype.val ⁻¹' P) g (s ^ 100) u (2.23 * g) 5

lemma total_count (h : Chosen F P s u) (v : V) :
    ((univ.filter fun e ↦ source X e = v ∨ dest u e = v).card : ℝ) ≤ 2.23 * g := by
  by_cases hv : v ∈ X
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.2.1 ⟨v,hv⟩)
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.imp Subtype.ext Subtype.ext⟩
  · have he : (univ.filter fun e ↦ source X e = v ∨ dest u e = v) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro e he
      rcases (mem_filter.mp he).2 with h₁ | h₂
      · exact hv (h₁ ▸ e.1.property)
      · exact hv (h₂ ▸ (u e).property)
    rw [he,card_empty,Nat.cast_zero]
    positivity

lemma in_count (h : Chosen F P s u) (v : V) :
    ((incoming (dest u) v).card : ℝ) ≤ 1.23 * g := by
  by_cases hv : v ∈ X
  · have hd : Disjoint (outgoing (source X) v) (incoming (dest u) v) := by
      refine disjoint_left.mpr ?_
      intro e he he'
      exact (h.1 e).2.ne (Subtype.ext (((mem_filter.mp he).2 : source X e = v).trans
        ((mem_filter.mp he').2 : dest u e = v).symm))
    have he : (univ.filter fun e ↦ source X e = v ∨ dest u e = v) =
        outgoing (source X) v ∪ incoming (dest u) v := by
      ext e
      simp [outgoing,incoming]
    have hc := total_count h v
    rw [he,card_union_of_disjoint hd,Nat.cast_add] at hc
    have hh : (g : ℝ) ≤ (outgoing (source X) v).card := by
      rw [← Set.ncard_coe_finset]
      simp only [outgoing,coe_filter,mem_univ,true_and]
      exact Nat.cast_le.mpr (enough v hv)
    linarith only [hc,hh]
  · have he : incoming (dest u) v = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro e he
      exact hv (((mem_filter.mp he).2 : dest u e = v) ▸ (u e).property)
    rw [he,card_empty,Nat.cast_zero]
    positivity

lemma lifted_sparse (h : Chosen F P s u) :
    LocalHall.Density (source X) (dest u) (s^100) 5 := by
  intro S hs
  let T : Finset X := (Subtype.val ⁻¹' (↑S : Set V) : Set X).toFinite.toFinset
  have ht : T.card ≤ S.card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro v hv
    have hv' := (Set.Finite.mem_toFinset _).mp (show v ∈ T from hv)
    exact hv'
  have hh := h.2.2 T (ht.trans hs)
  rw [← Set.ncard_coe_finset] at hh
  simp only [coe_filter,mem_univ,true_and] at hh
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_))
    (hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num)))
  intro e he
  exact ⟨(Set.Finite.mem_toFinset _).mpr he.1,(Set.Finite.mem_toFinset _).mpr he.2⟩

end

end Chvatal.V49.Private

end

/- Chvatal.V49.Private.Access -/
section

/-!
# Disjoint trees for a sparse set of roots

Choose the lists and tests before the set of roots is given. The Hall
assignment covers every possible parent, so simultaneous growth to the
prescribed depth gives disjoint binary trees. Their vertices outside
the roots all lie in the designated target set.
-/

namespace Chvatal.V49.Private

open Finset SimpleGraph Arcs Chvatal.Cells Quant
open scoped Classical

variable {V E : Type*} [Fintype V] {G : SimpleGraph V} {X P Q : Set V}
    {F : SimpleGraph X} {s : ℕ}

private theorem grow (M : Access V) (tail head : E → V)
    (harc : ∀ e, head e ∈ M.step (tail e)) (hadj : ∀ e, G.Adj (tail e) (head e))
    (htarget : ∀ e, head e ∈ P) (hP : P ⊆ X) (hQ : Q ⊆ X) (hd : Disjoint Q P)
    (child : ↥(parents M X Q s) × Fin 2 ↪ V)
    (hc : ∀ i, ∃ e, tail e = i.1.val ∧ head e = child i) :
    PrivateTrees G Q P ((2 ^ depth s : ℕ) : ℝ) := by
  let T : Branching G Q (parents M X Q s) P 2 := {
    child := child
    target := by
      intro i
      obtain ⟨e,_,he⟩ := hc i
      exact he ▸ htarget e
    adj := by
      intro i
      obtain ⟨e,he,he'⟩ := hc i
      rw [← he,← he']
      exact hadj e
    disjoint := hd }
  have hball (q : Q) (n : ℕ) (x : V) (hx : T.Reach q n x) :
      x ∈ M.ball q.val n ∧ x ∈ X := by
    induction n generalizing x with
    | zero =>
      rw [show x = q.val from hx]
      exact ⟨M.center _ _,hQ q.property⟩
    | succ n ih =>
      obtain ⟨y,hy,i,rfl,rfl⟩ := hx
      obtain ⟨e,he,he'⟩ := hc i
      refine ⟨M.step_ball.mpr ⟨_,(ih _ hy).1,?_⟩,hP (T.target i)⟩
      change child i ∈ M.step i.1.val
      rw [← he,← he']
      exact harc e
  refine ⟨fun q ↦ T.tree q (depth s),fun _ ↦ rfl,T.apart _,fun q ↦ T.contained q _,?_⟩
  intro q
  refine Nat.cast_le.mpr (T.leaves q ?_)
  intro n hn x hx
  obtain ⟨hh,hX⟩ := hball q n x hx
  exact ⟨⟨q.val,q.property,M.ball_mono _ hn.le hh⟩,hX⟩

theorem access_exact (hs : t^60000 ≤ s) (hsub : F ≤ G.induce X) (hP : P ⊆ X)
    (hd : ∀ v, ((F.neighborSet v).ncard : ℝ) ≤ 0.363 * f)
    (hl : ∀ v, 0.3 * f ≤ (((Subtype.val ⁻¹' P) ∩ F.neighborSet v).ncard : ℝ))
    (hsp : ∀ S : Finset X, S.card ≤ s ^ 100 →
      ((F.induce (↑S : Set X)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) :
    ∃ B : V ⊕ V → Finset V,
      (∀ x, ((B x).card : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ)) ∧
      (∀ v, (#{x | v ∈ B x} : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ)) ∧
      ∀ Q ⊆ X, Disjoint Q P →
        (∀ x, ((Q ∩ ↑(B x)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) →
        PrivateTrees G Q P ((2 ^ depth s : ℕ) : ℝ) := by
  obtain ⟨u,hu⟩ := Arcs.private_trees (R := fun _ : Unit ↦ Subtype.val ⁻¹' P)
    (by simp) (fun v _ ↦ hl v) hd hsp
  have hh : Chosen F P s u := hu
  let K := copies (source X) (dest u)
  let M := Access.ofArcs (source X) (dest u)
  have hk (x) : ((K.ball x (radius s)).card : ℝ) ≤ 2 * growth ^ radius s :=
    copy_volume _ _ (out_count X) (in_count hh) x _
  have hm (v) : ((M.step v).card : ℝ) ≤ step := by
    apply Access.ofArcs_degree
    intro x
    rw [step,add_sub_cancel_right]
    exact total_count hh x
  refine ⟨test K M s,test_size K M hs hk hm,test_incidence K M hs hk hm,?_⟩
  intro Q hQ hdis hroot
  obtain ⟨c,hc⟩ := assignment (source X) (dest u) (X := X) (K := K) (M := M) hs hk hm
    (copy_step _ _) enough (lifted_sparse hh) hroot
  exact grow M (source X) (dest u) (Access.arc_step _ _) (fun e ↦ hsub (hu.1 e).2)
    (fun e ↦ (hu.1 e).1) hP hQ hdis c hc

/-- The weaker bounds used by the collector. -/
theorem access (hs : t^60000 ≤ s) (hsub : F ≤ G.induce X) (hP : P ⊆ X)
    (hd : ∀ v, ((F.neighborSet v).ncard : ℝ) ≤ 0.363 * f)
    (hl : ∀ v, 0.3 * f ≤ (((Subtype.val ⁻¹' P) ∩ F.neighborSet v).ncard : ℝ))
    (hsp : ∀ S : Finset X, S.card ≤ s ^ 100 →
      ((F.induce (↑S : Set X)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) :
    ∃ B : V ⊕ V → Finset V,
      (∀ x, ((B x).card : ℝ) ≤ (s : ℝ) ^ (2.1436 : ℝ)) ∧
      (∀ v, (#{x | v ∈ B x} : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) ∧
      ∀ Q ⊆ X, Disjoint Q P →
        (∀ x, ((Q ∩ ↑(B x)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (1.9754 : ℝ)) →
        PrivateTrees G Q P ((s : ℝ) ^ (0.0001 : ℝ)) := by
  obtain ⟨B,hB,hv,hQ⟩ := access_exact hs hsub hP hd hl hsp
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast one_le hs
  refine ⟨B,hB,fun v ↦ (hv v).trans (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)),?_⟩
  intro Q hq hdis hroot
  obtain ⟨T,hr,ha,hc,hl'⟩ := hQ Q hq hdis hroot
  exact ⟨T,hr,ha,hc,fun q ↦ le_trans (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))
    ((leaf_cost hs).trans (hl' q))⟩

end Chvatal.V49.Private

end
