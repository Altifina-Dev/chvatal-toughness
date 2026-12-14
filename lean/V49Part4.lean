import Chvatal.Modules.Colors
import Chvatal.V49.Range
import V49Part1
import V49Part2
import V49Part3

/- Chvatal.V49.Colours.Law -/
section

/-!
# The assignment of colours in Stage 7

Every vertex makes a single choice. The outcome none accounts for
the unused probability and is compulsory outside the available set.
At level one the six colours for cores and connectors are replaced
by the colour neg, which records the vertices of the first switch set.
-/

namespace Chvatal.V49.Quant

open Finset LocalLemma
open scoped Classical

inductive Colour
  | A | W | Af | Bf | Cf | Z | W' | pos | neg | S₂ | A₀ | A₀' | A₀''
  deriving DecidableEq

namespace Colour

noncomputable section

def all : Finset Colour :=
  {A,W,Af,Bf,Cf,Z,W',pos,neg,S₂,A₀,A₀',A₀''}

instance : Fintype Colour := ⟨all,by intro c; cases c <;> simp [all]⟩

lemma card : Fintype.card Colour = 13 := by decide

def allowed (c : Colour) (first : Bool) : Bool :=
  match c with
  | .A | .W | .Af | .Bf | .Cf | .Z => !first
  | .neg => first
  | _ => true

def p : Colour → ℝ
  | .A | .W | .Af | .Bf => 0.041
  | .Cf => 0.102
  | .Z => 0.05625
  | .W' => 0.304
  | .pos => 0.085
  | .neg => 0.329
  | .S₂ => 0.1395
  | .A₀ => 0.108
  | .A₀' => 0.008
  | .A₀'' => 0.026

lemma positive (c : Colour) : 0 < c.p := by cases c <;> norm_num [p]

def prob (first : Bool) (c : Colour) : ℝ := if c.allowed first then c.p else 0

lemma total (first : Bool) :
    ∑ c, prob first c = if first then (0.9995:ℝ) else 0.99275 := by
  change (∑ c ∈ all, prob first c) = _
  cases first <;> norm_num [all,prob,allowed,p]

variable {V : Type*} [DecidableEq V] (X L : Finset V)

def weight (v : V) (c : Colour) : ℝ := if v ∈ X then prob (decide (v ∈ L)) c else 0

lemma weight_nonneg (v : V) (c : Colour) : 0 ≤ weight X L v c := by
  unfold weight prob
  split_ifs <;> first | exact le_rfl | exact c.positive.le

lemma weight_total (v : V) : ∑ c, weight X L v c ≤ 1 := by
  by_cases hv : v ∈ X
  · simp only [weight,ite_eq_left hv,total]
    split <;> norm_num
  · simp [weight,hv]

def law : ProductLaw (fun _ : V ↦ Option Colour) where
  mass v := fun
    | none => 1 - ∑ c, weight X L v c
    | some c => weight X L v c
  nonneg := by
    rintro v (_|c)
    · exact sub_nonneg.mpr (weight_total X L v)
    · exact weight_nonneg X L v c
  total := by intro v; rw [Fintype.sum_option]; simp

end

end Colour

end Chvatal.V49.Quant

end

/- Chvatal.V49.Colours.Tests -/
section

/-!
# Colour tests, expected counts and relative errors

The list size includes all entries, including the unavailable
vertices. Compatibility with the level rule is required on the
available part only. Every indicator vanishes outside its own list.
-/

namespace Chvatal.V49.Quant.Colour

open Finset LocalLemma Modules.Probabilities
open scoped Classical

noncomputable section

def quota : Colour → ℕ
  | .S₂ | .pos | .neg | .W' => 724
  | .A₀ | .A₀' | .A₀'' => 974
  | .Z => 995
  | _ => 1000

def error : Colour → ℝ
  | .Z => 0.001
  | .S₂ | .neg | .A₀ | .W' | .Cf => 0.005
  | _ => 0.02

lemma rates (c : Colour) :
    (c.error = 0.02 ∧ 7 ≤ c.p*c.quota) ∨
    (c.error = 0.005 ∧ 90 ≤ c.p*c.quota) ∨
    (c.error = 0.001 ∧ 55 ≤ c.p*c.quota ∧ c = .Z) := by
  cases c <;> norm_num [error,p,quota]

variable {V : Type*} [DecidableEq V] (X L S : Finset V) (c : Colour)

structure Valid : Prop where
  allowed : ∀ v ∈ S ∩ X, c.allowed (decide (v ∈ L)) = true
  long : 10^9 ≤ S.card
  many : c.quota*S.card ≤ 1000*(S ∩ X).card
  large : c = .Z → 10^12 ≤ S.card

def eligible := X.filter (fun v ↦ c.allowed (decide (v ∈ L)) = true)

def classes (u : V → Option Colour) (c : Colour) := color c (eligible X L c) u

lemma disjoint_classes (u : V → Option Colour) :
    Pairwise (fun i j ↦ Disjoint (classes X L u i) (classes X L u j)) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj ↦ h (Option.some.inj
    ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

lemma permitted (u : V → Option Colour) : classes X L u c ⊆ eligible X L c :=
  filter_subset _ _

def indicator := score c (S ∩ eligible X L c)

lemma indicator_zero (v : V) (hv : v ∉ S) (y : Option Colour) : indicator X L S c v y = 0 := by
  simp [indicator,score,hv]

lemma indicator_nonneg (v : V) (y : Option Colour) : 0 ≤ indicator X L S c v y := by
  unfold indicator score
  split <;> norm_num

lemma indicator_le (v : V) (y : Option Colour) : indicator X L S c v y ≤ 1 := by
  unfold indicator score
  split <;> norm_num

variable [Fintype V]

lemma count (u : V → Option Colour) :
    (∑ v, indicator X L S c v (u v)) = ((S ∩ classes X L u c).card : ℝ) := by
  unfold indicator
  rw [score_sum]
  have he : color c (S ∩ eligible X L c) u = S ∩ classes X L u c := by
    ext; simp [classes,color,and_assoc]
  rw [he]

variable {X L S c}

lemma Valid.mean (h : Valid X L S c) :
    (law X L).mean (indicator X L S c) = c.p * (S ∩ X).card := by
  have he (v : V) : (∑ y, (law X L).mass v y * indicator X L S c v y) =
      if v ∈ S ∩ X then c.p else 0 := by
    by_cases hv : v ∈ S
    · by_cases hx : v ∈ X
      · have ha := h.allowed v (mem_inter.mpr ⟨hv,hx⟩)
        simp [indicator,score,eligible,hv,hx,ha,law,weight,prob]
      · simp [indicator,score,eligible,hx]
    · simp [indicator,score,hv]
  unfold ProductLaw.mean
  have hs : univ.filter (fun v ↦ v ∈ S ∩ X) = S ∩ X := by ext v; simp
  rw [sum_congr rfl (fun v _ ↦ he v),← sum_filter,hs]
  simp [mul_comm,nsmul_eq_mul]

lemma Valid.rate (h : Valid X L S c) :
    (c.error = 0.02 ∧ 0.007*S.card ≤ (law X L).mean (indicator X L S c)) ∨
    (c.error = 0.005 ∧ 0.09*S.card ≤ (law X L).mean (indicator X L S c)) ∨
    (c.error = 0.001 ∧ 0.055*S.card ≤ (law X L).mean (indicator X L S c) ∧ 10^12 ≤ S.card) := by
  rw [h.mean]
  have hh : (c.quota:ℝ)*S.card ≤ 1000*(S ∩ X).card := by exact_mod_cast h.many
  have hh' := mul_le_mul_of_nonneg_left hh c.positive.le
  rcases rates c with ⟨he,hp⟩|⟨he,hp⟩|⟨he,hp,hz⟩
  · exact .inl ⟨he,by linarith only [hh',mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg S.card)]⟩
  · refine .inr (.inl ⟨he,?_⟩)
    linarith only [hh',mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg S.card)]
  · refine .inr (.inr ⟨he,?_,h.large hz⟩)
    linarith only [hh',mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg S.card)]

end

end Chvatal.V49.Quant.Colour

end

/- Chvatal.V49.Colours.Bounds -/
section

/-!
# Consequences of the simultaneous relative errors

The same number of available entries is used for both colours in
the first-level patch ratio. The lower bound on availability is
only needed for the individual counts.
-/

namespace Chvatal.V49.Quant.Colour

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

def Hit (c : Colour) (m n : ℕ) :=
  (1-c.error)*(c.p*m) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+c.error)*(c.p*m)

variable {m n o r : ℕ} {c : Colour}

lemma Hit.access (h : Hit .S₂ m n) (hm : 724*r ≤ 1000*m) : r ≤ 10*n := by
  have hh : 724*(r:ℝ) ≤ 1000*m := by exact_mod_cast hm
  have hlo := h.1
  norm_num [error,p] at hlo
  have : (r:ℝ) ≤ 10*n := by linarith only [hh,hlo,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast this

lemma Hit.switch (h : Hit .pos m n) (hm : 724*r ≤ 1000*m) : 6*r ≤ 100*n := by
  have hh : 724*(r:ℝ) ≤ 1000*m := by exact_mod_cast hm
  have hlo := h.1
  norm_num [error,p] at hlo
  have : 6*(r:ℝ) ≤ 100*n := by linarith only [hh,hlo,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast this

lemma Hit.patch (h : Hit .neg m n) (hw : Hit .W' m o) (hm : 724*r ≤ 1000*m) (hr : m ≤ r) :
    236*r ≤ 1000*n ∧ 1000*n ≤ 331*r ∧ 1000*o ≤ 934*n := by
  have hh : 724*(r:ℝ) ≤ 1000*m := by exact_mod_cast hm
  have hh' : (m:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hl,hu⟩ := h
  have hw' := hw.2
  norm_num [error,p] at hl hu hw'
  have hc : 236*(r:ℝ) ≤ 1000*n ∧ 1000*(n:ℝ) ≤ 331*r ∧ 1000*(o:ℝ) ≤ 934*n := by
    refine ⟨?_,?_,?_⟩ <;> linarith only [hh,hh',hl,hu,hw',Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast hc

lemma Hit.trees (h : Hit .W' m n) (hm : 995*r ≤ 1000*m) (hr : m ≤ r) :
    3*r ≤ 10*n ∧ 1000*n ≤ 306*r := by
  have hh : 995*(r:ℝ) ≤ 1000*m := by exact_mod_cast hm
  have hh' : (m:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hl,hu⟩ := h
  norm_num [error,p] at hl hu
  have hc : 3*(r:ℝ) ≤ 10*n ∧ 1000*(n:ℝ) ≤ 306*r := by
    constructor <;> linarith only [hh,hh',hl,hu,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast hc

lemma Hit.connectors (h : Hit .Z m n) (hm : 995*r ≤ 1000*m) (hr : m ≤ r) :
    5591*r ≤ 100000*n ∧ 100000*n ≤ 5631*r := by
  have hh : 995*(r:ℝ) ≤ 1000*m := by exact_mod_cast hm
  have hh' : (m:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hl,hu⟩ := h
  norm_num [error,p] at hl hu
  have hc : 5591*(r:ℝ) ≤ 100000*n ∧ 100000*(n:ℝ) ≤ 5631*r := by
    constructor <;> linarith only [hh,hh',hl,hu,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast hc

lemma Hit.representatives (h : Hit .A₀' m n) (hm : 995*r ≤ 1000*m) : 76*r ≤ 10000*n := by
  have hh : 995*(r:ℝ) ≤ 1000*m := by exact_mod_cast hm
  have hlo := h.1
  norm_num [error,p] at hlo
  have : 76*(r:ℝ) ≤ 10000*n := by linarith only [hh,hlo,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast this

lemma Hit.cover (h : Hit c r n) (hc : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf) :
    0.98*0.041*r ≤ (n:ℝ) ∧ (n:ℝ) ≤ 1.02*0.041*r := by
  rcases hc with rfl|rfl|rfl|rfl <;> norm_num [Hit,p,error] at h ⊢ <;>
    constructor <;> linarith only [h.1,h.2]

lemma Hit.fraction (h : Hit c r n) (hc : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf) :
    β*r ≤ (n:ℝ) ∧ 20*n ≤ r := by
  obtain ⟨hl,hu⟩ := h.cover hc
  have : 20*(n:ℝ) ≤ r := by linarith only [hu,Nat.cast_nonneg (α := ℝ) r]
  exact ⟨by unfold β; linarith only [hl,Nat.cast_nonneg (α := ℝ) r],by exact_mod_cast this⟩

lemma Hit.final_cover (h : Hit .Cf r n) :
    0.995*0.102*r ≤ (n:ℝ) ∧ r ≤ 10*n := by
  have hlo := h.1
  norm_num [error,p] at hlo
  have : (r:ℝ) ≤ 10*n := by linarith only [hlo,Nat.cast_nonneg (α := ℝ) r]
  exact ⟨by linarith only [hlo],by exact_mod_cast this⟩

variable {V : Type*} [DecidableEq V] {X L S : Finset V}
    {B : Set (Finset V × Colour)} {Y : Colour → Finset V}

structure Draw (X L : Finset V) (B : Set (Finset V × Colour)) (Y : Colour → Finset V) : Prop where
  permitted : ∀ c, Y c ⊆ eligible X L c
  disjoint : Pairwise (fun i j ↦ Disjoint (Y i) (Y j))
  rows : ∀ S c, (S,c) ∈ B → Hit c (S ∩ X).card (S ∩ Y c).card

lemma Draw.subset (h : Draw X L B Y) (c : Colour) : Y c ⊆ X :=
  (h.permitted c).trans (filter_subset _ _)

lemma Draw.full (h : Draw X L B Y) (hs : S ⊆ X) (hb : (S,c) ∈ B) :
    Hit c S.card (S ∩ Y c).card := by
  have hh := h.rows _ _ hb
  rwa [inter_eq_left.mpr hs] at hh

end

end Chvatal.V49.Quant.Colour

end

/- Chvatal.V49.Stage.Incidence -/
section

/-!
# One incidence estimate for the ordinary and independent-set tests

We count tests of a given original length r. Adding a fixed amount
to that length will absorb both the number of short tests and the
two choices of tail in the local lemma.
-/

namespace Chvatal.V49.Stage

open Real Finset Quant Quant.Rare LocalLemma
open Join.Sample (tests)
open scoped Classical

noncomputable section

def bound (r : ℕ) :=
  1000*f + (if ∃ j : ℕ, 0 < j ∧ r = 10^30*j then
    100*10000*10^30*(10^20*(10^30)^2)^(2*(r/10^30)) else 0)

lemma count (r : ℕ) : (bound r : ℝ) ≤ exp (98 + 0.0000000005*r) := by
  have hh : (10:ℝ)^36 ≤ exp 87 :=
    (decimal 36).trans (exp_le_exp.mpr (by norm_num))
  have ha : ((1000*f:ℕ):ℝ) ≤ exp (88 + 0.0000000005*r) := by
    refine le_trans (b := 2*10^36) (by norm_num [f]) ?_
    have he : 2 ≤ exp (1 + 0.0000000005*r) := by
      linarith only [add_one_le_exp (1 + 0.0000000005*r),Nat.cast_nonneg (α := ℝ) r]
    refine (mul_le_mul he hh (by positivity) (by positivity)).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have hb : (↑(if ∃ j : ℕ, 0 < j ∧ r = 10^30*j then
      100*10000*10^30*(10^20*(10^30)^2)^(2*(r/10^30)) else 0 : ℕ) : ℝ) ≤
      exp (88 + 0.0000000005*r) := by
    split
    case isFalse => rw [Nat.cast_zero]; exact (exp_pos _).le
    case isTrue h =>
      obtain ⟨j,_,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 10^30)]
      push_cast
      have hb : (10:ℝ)^20*(10^30)^2 ≤ exp 192 :=
        (le_trans (by norm_num) (decimal 80)).trans (exp_le_exp.mpr (by norm_num))
      have hc : (100:ℝ)*10000*10^30 ≤ exp 87 := le_trans (by norm_num) hh
      norm_num at hb hc
      refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hb (2*j))
        (by positivity) (by positivity)).trans ?_
      rw [← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
  unfold bound
  rw [Nat.cast_add]
  refine (add_le_add ha hb).trans ?_
  rw [← two_mul,show (98:ℝ) + 0.0000000005*r = 10 + (88 + 0.0000000005*r) by ring,exp_add 10]
  exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 10] : (2:ℝ) ≤ exp 10) (exp_pos _).le

def shift : ℕ := 200000000000
def rate : ℝ := 0.000000001

lemma cost_shift (r : ℕ) :
    -rate * ((r+shift : ℕ):ℝ) + -2*((r:ℝ)*0.0000000001) = -200 - 0.0000000012*r := by
  unfold rate shift
  push_cast
  ring

lemma series : exp (-(rate/2) * shift) / (1 - exp (-(rate/2))) ≤ 0.0000000001 := by
  have h₁ : exp (-(rate/2) * shift) ≤ 1/(10:ℝ)^40 := by
    rw [neg_mul, exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((decimal 40).trans (exp_le_exp.mpr (by norm_num [rate,shift])))
  have h₂ : exp (-(rate/2)) ≤ 0.99999999975 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num))
    norm_num [rate]
  rw [div_le_iff₀ (by linarith only [h₂] : 0 < 1-exp (-(rate/2)))]
  linarith only [h₁,h₂]

variable {V I : Type*} [DecidableEq V] [Fintype I]

lemma shifted_count (S : I → Finset V)
    (hc : ∀ x r, ((tests S (fun i ↦ (S i).card) x r).card:ℝ) ≤ exp (98 + 0.0000000005*r))
    (x : V) (r : ℕ) :
    ((tests (fun i : I × Bool ↦ S i.1) (fun i ↦ (S i.1).card + shift) x r).card : ℝ) ≤
      exp (rate*r/2) := by
  by_cases hr : shift ≤ r
  · have he : tests (fun i : I × Bool ↦ S i.1) (fun i ↦ (S i.1).card + shift) x r =
        (tests S (fun i ↦ (S i).card) x (r-shift)) ×ˢ (univ : Finset Bool) := by
      ext i
      simp only [tests,testsAt,mem_filter,mem_univ,true_and,mem_product,and_true]
      have he : (S i.1).card + shift = r ↔ (S i.1).card = r-shift := by omega
      simp only [he]
    rw [he,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    have he₂ : 2 ≤ exp 2 := by linarith only [add_one_le_exp 2]
    refine (mul_le_mul (hc x (r-shift)) he₂ (by norm_num) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,Nat.cast_sub hr]
    norm_num [rate,shift]
    linarith
  have he : tests (fun i : I × Bool ↦ S i.1) (fun i ↦ (S i.1).card + shift) x r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have : (S i.1).card + shift = r := (mem_filter.mp hi).2
    omega
  rw [he, card_empty, Nat.cast_zero]
  exact (exp_pos _).le

end

end Chvatal.V49.Stage

end

/- Chvatal.V49.Stage.Tails -/
section

/-!
# A single probability bound for all the tests of Stage 7

Tilt by the allowed relative error. The small error for the
connector set is used only on long lists, so its exponent also
pays a fixed charge of 200 per test.
-/

namespace Chvatal.V49.Stage

open Real LocalLemma

noncomputable section

def Admissible (δ μ : ℝ) (r : ℕ) :=
  (δ = 0.02 ∧ 0.007*r ≤ μ) ∨ (δ = 0.005 ∧ 0.09*r ≤ μ) ∨
    (δ = 0.001 ∧ 0.055*r ≤ μ ∧ 10^12 ≤ r)

variable {δ μ : ℝ} {r : ℕ}

lemma Admissible.tilts (h : Admissible δ μ r) :
    0 < δ ∧ 0 ≤ μ ∧ exp δ ≤ 1 + δ + 0.6*δ^2 ∧ exp (-δ) ≤ 1 - δ + 0.6*δ^2 := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h,_⟩ <;>
    refine ⟨by norm_num,le_trans (by positivity) h,?_,?_⟩
  all_goals
    first
    | rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.quadratic_le_exp_of_nonneg (by norm_num)) (by norm_num))
      norm_num
    | refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 4)) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]

lemma Admissible.cost (h : Admissible δ μ r) (hr : 10^9 ≤ r) :
    200 + 0.0000000012*r ≤ 0.4*δ^2*μ := by
  have hh : (10:ℝ)^9 ≤ r := by exact_mod_cast hr
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h,h'⟩
  · linarith only [h,hh]
  · linarith only [h,hh]
  · have hh' : (10:ℝ)^12 ≤ r := by exact_mod_cast h'
    linarith only [h,hh']

variable {V : Type*} [Fintype V] [DecidableEq V] {Y : V → Type*}
    [∀ v, Fintype (Y v)] (D : ProductLaw Y)

def miss (g : ∀ v, Y v → ℝ) (δ μ : ℝ) (b : Bool) : Set (∀ v, Y v) :=
  if b then {u | (1+δ)*μ < ∑ v, g v (u v)}
  else {u | ∑ v, g v (u v) < (1-δ)*μ}

omit [DecidableEq V] [∀ v, Fintype (Y v)] in
lemma miss_dep (S : Finset V) (g : ∀ v, Y v → ℝ) (h : ∀ v, v ∉ S → ∀ y, g v y = 0)
    (b : Bool) : Depends (miss g δ μ b) S := by
  intro u w hw
  have he : ∑ v, g v (u v) = ∑ v, g v (w v) := by
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : v ∈ S
    · rw [hw v hv]
    · rw [h v hv,h v hv]
  cases b <;> simp only [miss, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, he]

lemma miss_bound (g : ∀ v, Y v → ℝ) (hg : ∀ v y, 0 ≤ g v y) (hg' : ∀ v y, g v y ≤ 1)
    (h : Admissible δ (D.mean g) r) (hr : 10^9 ≤ r) (b : Bool) :
    D.law.prob (miss g δ (D.mean g) b) ≤ exp (-200 - 0.0000000012*r) := by
  obtain ⟨hd,hm,hp,hn⟩ := h.tilts
  cases b
  · refine (D.tilted_bound g hg hg' (-δ) (-δ*((1-δ)*D.mean g)) _
      (fun _ hu ↦ mul_le_mul_of_nonpos_left (le_of_lt hu) (neg_nonpos.mpr hd.le))).trans
      (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hn hm,h.cost hr]
  · refine (D.tilted_bound g hg hg' δ (δ*((1+δ)*D.mean g)) _
      (fun _ hu ↦ mul_le_mul_of_nonneg_left (le_of_lt hu) hd.le)).trans
      (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hp hm,h.cost hr]

end

end Chvatal.V49.Stage

end

/- Chvatal.V49.Stage.Simultaneous -/
section

/-!
# Simultaneous tests for the sets of Stage 7

We charge a row of size r the value exp(−200 − 10⁻⁹ r) on each
side. Counting length r as r + 2·10¹¹ lets the same geometric
sum handle the ordinary rows, connector rows and expansion rows.
-/

namespace Chvatal.V49.Stage

open Real Finset LocalLemma
open Join.Sample (tests)
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {Y : V → Type*}
    [∀ v, Fintype (Y v)] (D : ProductLaw Y)

theorem simultaneous (S : I → Finset V) (g : I → ∀ v, Y v → ℝ) (δ : I → ℝ)
    (hg : ∀ i v y, 0 ≤ g i v y) (hg' : ∀ i v y, g i v y ≤ 1)
    (off : ∀ i v, v ∉ S i → ∀ y, g i v y = 0)
    (hl : ∀ i, 10^9 ≤ (S i).card) (ht : ∀ i, Admissible (δ i) (D.mean (g i)) (S i).card)
    (hc : ∀ x r, ((tests S (fun i ↦ (S i).card) x r).card:ℝ) ≤ exp (98 + 0.0000000005*r)) :
    ∃ u : ∀ v, Y v, ∀ i,
      (1-δ i)*D.mean (g i) ≤ ∑ v, g i v (u v) ∧
        ∑ v, g i v (u v) ≤ (1+δ i)*D.mean (g i) := by
  let U (i : I × Bool) := S i.1
  let len (i : I × Bool) := (U i).card + shift
  let bad (i : I × Bool) := miss (g i.1) (δ i.1) (D.mean (g i.1)) i.2
  have hd (i) : Depends (bad i) (U i) := miss_dep _ _ (off i.1) _
  have half (i) : exp (-rate * len i) ≤ 1/2 := by
    rw [neg_mul,exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num))
    unfold len
    rw [Nat.cast_add]
    norm_num [shift,rate]
    linarith only [Nat.cast_nonneg (α := ℝ) (U i).card]
  have ha (x) : load U (fun i ↦ exp (-rate * len i)) x ≤ 0.0000000001 :=
    (load_by_length (by norm_num [rate] : 0 < rate) U len (m := shift)
      (fun i ↦ Nat.le_add_left _ _) x (shifted_count S hc x)).trans series
  have hp : 0 < D.law.prob (avoid bad univ) := by
    refine D.of_uniform_incidence hd (fun _ ↦ (exp_pos _).le) half ha ?_
    intro i
    rw [← exp_add]
    unfold len
    rw [cost_shift]
    exact miss_bound D _ (hg i.1) (hg' i.1) (ht i.1) (hl i.1) i.2
  obtain ⟨u,hu⟩ := D.law.nonempty_of_pos hp
  exact ⟨u,fun i ↦ ⟨le_of_not_gt (hu (i,false) (mem_univ _)),
    le_of_not_gt (hu (i,true) (mem_univ _))⟩⟩

end

end Chvatal.V49.Stage

end

/- Chvatal.V49.Colours.Draw -/
section

/-!
# Simultaneously meeting the colour counts

A test is a pair consisting of a row and a colour. Only the
original rows enter the incidence bound. All classes come from
one outcome, so in particular they are pairwise disjoint.
-/

namespace Chvatal.V49.Quant.Colour

open Finset Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {X L : Finset V}
    {B : Set (Finset V × Colour)}

theorem choose (hv : ∀ i : ↥B, Valid X L i.val.1 i.val.2)
    (hc : ∀ x r, ((tests (fun i : ↥B ↦ i.val.1) (fun i ↦ i.val.1.card) x r).card : ℝ) ≤
      Real.exp (98 + 0.0000000005*r)) :
    ∃ Y : Colour → Finset V, Draw X L B Y := by
  let S (i : ↥B) := i.val.1
  let c (i : ↥B) := i.val.2
  let g (i : ↥B) := indicator X L (S i) (c i)
  obtain ⟨u,hu⟩ := Stage.simultaneous (law X L) S g (fun i ↦ (c i).error)
    (fun i ↦ indicator_nonneg X L (S i) (c i)) (fun i ↦ indicator_le X L (S i) (c i))
    (fun i ↦ indicator_zero X L (S i) (c i)) (fun i ↦ (hv i).long)
    (fun i ↦ (hv i).rate) hc
  refine ⟨classes X L u,fun j ↦ permitted X L j u,disjoint_classes X L u,?_⟩
  intro T j hj
  let i : ↥B := ⟨(T,j),hj⟩
  have hh := hu i
  unfold g S c at hh
  rw [count,(hv i).mean] at hh
  exact hh

end

end Chvatal.V49.Quant.Colour

end

/- Chvatal.V49.Colours.Host -/
section

/-!
# Host children and the two switch sets

The long rows include every list and every patch neighbourhood.
For a first-level patch, the neighbourhood is contained in the
first level, so the two colour counts use the same available set.
-/

namespace Chvatal.V49.Quant.Colour

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {L : Finset V} {B : Set (Finset V × Colour)} {Y : Colour → Finset V}
    {R : AllReserves G x y}

structure HostRows (R : AllReserves G x y) (L : Finset V) (B : Set (Finset V × Colour)) : Prop where
  level : ∀ v, R.host.levels.level v = 1 → v ∈ L
  includeRow : ∀ S ∈ allRows R.host.levels R.host.patches R.host.factor,
    ∀ c, Valid R.available L S c → (S,c) ∈ B

namespace HostRows

variable (h : HostRows R L B) (hd : Draw R.available L B Y)

include h hd in
lemma children : Modules.Children G R.host.selected (Y .A₀) 5 := by
  refine R.host.first.five R.host.sub R.host.degree R.small ?_
  intro v
  have host : offers R.host.factor univ v ∈ allRows R.host.levels R.host.patches R.host.factor :=
    .inl (host_row R.host.degree v)
  have he (S : Finset V) :
      offers R.host.factor univ v ∩ S = offers R.host.factor S v := by
    ext; simp [offers,and_comm]
  have hv : Valid R.available L (offers R.host.factor univ v) .A₀ := by
    refine ⟨fun _ _ ↦ rfl,?_,?_,by simp⟩
    · rw [factor_card R.host.degree]
      decide
    · rw [factor_card R.host.degree,he]
      exact R.host_factor v
  have hh := (hd.rows _ _ (h.includeRow _ host _ hv)).1
  rw [he,he] at hh
  change (0.995:ℝ)*0.108*(offers R.host.factor R.available v).card ≤ _
  norm_num [p,error] at hh
  linarith only [hh]

include h hd in
lemma common {S : Finset V} (hs : S ∈ longRows R.host.levels R.host.patches)
    {c : Colour} (ha : ∀ a, c.allowed a = true) (hq : c.quota = 724) (hz : c ≠ .Z) :
    Hit c (S ∩ R.available).card (S ∩ Y c).card := by
  refine hd.rows S c (h.includeRow S (.inr hs) c ⟨fun _ _ ↦ ha _,?_,?_,fun he ↦ (hz he).elim⟩)
  · exact (by decide : 10^9 ≤ b).trans (R.host.stages.long_bank.size S hs).1
  · rw [hq]
    exact R.long S hs

include h hd in
lemma access (v : V) (hv : (R.host.levels.list v).card = b) :
    b ≤ 10*(R.host.levels.list v ∩ Y .S₂).card := by
  have hs : R.host.levels.list v ∈ longRows R.host.levels R.host.patches :=
    .inl (.inr ⟨v,hv.ge,rfl⟩)
  exact hv.ge.trans ((h.common hd hs (c := .S₂) (fun _ ↦ rfl) rfl (by decide)).access
    (R.long _ hs))

include h hd in
lemma patch {D : Finset V} (hD : D ∈ R.host.levels.patches) (v : V) (hv : v ∈ D) :
    let S := offers R.host.patches univ v
    6*S.card ≤ 100*(S ∩ Y .pos).card ∧
    (R.host.levels.level v = 1 →
      236*S.card ≤ 1000*(S ∩ Y .neg).card ∧ 1000*(S ∩ Y .neg).card ≤ 331*S.card ∧
      1000*(S ∩ Y .W').card ≤ 934*(S ∩ Y .neg).card) := by
  let S := offers R.host.patches univ v
  have hs : S ∈ longRows R.host.levels R.host.patches :=
    .inl (.inl ⟨v,R.host.stages.merged.minDegree D hD v hv,rfl⟩)
  have hm := R.long S hs
  refine ⟨(h.common hd hs (c := .pos) (fun _ ↦ rfl) rfl (by decide)).switch hm,?_⟩
  intro hl
  obtain ⟨j,_,_,hj⟩ := (R.host.stages.valid.patches_ok D hD).2
  have he : S ⊆ D := by
    unfold S
    rw [R.host.stages.merged.internal D hD v hv]
    exact filter_subset _ _
  have hn : Valid R.available L S .neg := by
    refine ⟨?_,(by decide : 10^9 ≤ b).trans (R.host.stages.long_bank.size S hs).1,hm,by simp⟩
    intro w hw
    have hh := h.level w ((hj w (he (mem_inter.mp hw).1)).trans ((hj v hv).symm.trans hl))
    simp [allowed,hh]
  exact (hd.rows S .neg (h.includeRow S (.inr hs) _ hn)).patch
    (h.common hd hs (c := .W') (fun _ ↦ rfl) rfl (by decide)) hm (card_le_card inter_subset_left)

end HostRows

end

end Chvatal.V49.Quant.Colour

end

/- Chvatal.V49.Incidence.Base -/
section

/-!
# Incidence of lists at a fixed length

The same bound holds on a disjoint union. A point on a test list
determines the part from which it came. We use this first on cores
inside each module and then on the modules of a given level range.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {D : Set (Set V)}
    {A B : Set (Finset V)} {a b : ℕ → ℕ}

def Through (A : Set (Finset V)) (v : V) (r : ℕ) :=
  {S | S ∈ A ∧ v ∈ S ∧ S.card = r}

structure Bound (A : Set (Finset V)) (a : ℕ → ℕ) : Prop where
  long : ∀ S ∈ A, f₀ ≤ S.card
  load : ∀ v r, (Through A v r).ncard ≤ a r

omit [DecidableEq V] [Fintype V] in
lemma Bound.union (h : Bound A a) (k : Bound B b) :
    Bound (A ∪ B) (fun r ↦ a r + b r) := by
  refine ⟨fun S hs ↦ hs.elim (h.long _) (k.long _),?_⟩
  intro v r
  have he : Through (A ∪ B) v r = Through A v r ∪ Through B v r := by
    ext; exact or_and_right
  rw [he]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h.load v r) (k.load v r))

omit [DecidableEq V] in
lemma bank {m n d : ℕ} (h : Bank A m n d) (hm : f₀ ≤ m) :
    Bound A (fun _ ↦ d) :=
  ⟨fun S hs ↦ hm.trans (h.size S hs).1,
    fun v r ↦ (Set.ncard_le_ncard (show Through A v r ⊆ {S | S ∈ A ∧ v ∈ S}
      from fun _ hs ↦ ⟨hs.1,hs.2.1⟩)).trans (h.count v)⟩

def spread (D : Set (Set V)) (L : ∀ i : ↥D, Set (Finset (Vertices D i))) :=
  {S : Finset V | ∃ i : ↥D, ∃ U ∈ L i, U.image Subtype.val = S}

variable {L : ∀ i : ↥D, Set (Finset (Vertices D i))}

omit [Fintype V] in
lemma spread_long {m : ℕ} (h : ∀ i, ∀ U ∈ L i, m ≤ U.card) :
    ∀ S ∈ spread D L, m ≤ S.card := by
  rintro _ ⟨i,U,hu,rfl⟩
  rw [card_image_of_injective _ Subtype.val_injective]
  exact h i U hu

lemma spread_bound (hd : D.PairwiseDisjoint id) (h : ∀ i, Bound (L i) a) :
    Bound (spread D L) a := by
  refine ⟨spread_long (fun i ↦ (h i).long),?_⟩
  intro v r
  by_cases hv : ∃ i : ↥D, v ∈ i.val
  case neg =>
    have he : Through (spread D L) v r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨⟨i,U,_,rfl⟩,hx,_⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact hv ⟨i,x.property⟩
    rw [he,Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨i,hi⟩ := hv
  let z : Vertices D i := ⟨v,hi⟩
  have hs : Through (spread D L) v r ⊆
      (fun U : Finset (Vertices D i) ↦ U.image Subtype.val) '' Through (L i) z r := by
    rintro _ ⟨⟨j,U,hu,rfl⟩,hx,he⟩
    obtain ⟨x,hx,hv⟩ := mem_image.mp hx
    have hij : j = i := by
      refine Subtype.ext ?_
      by_contra hn
      exact Set.disjoint_left.mp (hd j.property i.property hn) x.property (hv.symm ▸ hi)
    subst j
    rw [card_image_of_injective _ Subtype.val_injective] at he
    exact ⟨U,⟨hu,(show x = z from Subtype.ext hv) ▸ hx,he⟩,rfl⟩
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans ((h i).load z r))

def factorRows (F : SimpleGraph V) := Set.range (offers F univ)

omit [DecidableEq V] in
lemma factor_bound {F : SimpleGraph V} (hd : ∀ x, (F.neighborSet x).ncard = f) :
    Bound (factorRows F) (fun _ ↦ f) := by
  have he : factorRows F = rows (offers F univ) f := by
    ext S
    exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,(factor_card hd x).ge,hx⟩,fun ⟨x,_,hx⟩ ↦ ⟨x,hx⟩⟩
  rw [he]
  exact bank (bank_nbrs (fun x ↦ (factor_card hd x).le)) (by decide)

def expansionCost (r : ℕ) :=
  if ∃ j : ℕ, 0 < j ∧ r = coreScale*j then
    10000*coreScale*(10^20*coreScale^2)^(2*(r/coreScale))
  else 0

def ForExpansion (G : SimpleGraph V) (A : Set (Finset V)) :=
  ∀ P : Finset V, (∀ S ∈ A, 0.98*0.041*S.card ≤ ((S ∩ P).card : ℝ)) → Expands G P t

lemma expansion_bank {G : SimpleGraph V} (h : CoreTests G) :
    ∃ A : Set (Finset V), Bound A expansionCost ∧ ForExpansion G A := by
  obtain ⟨H,U,n,hn,hs,hi,hx⟩ := h
  refine ⟨Set.range U,⟨?_,?_⟩,fun P hp ↦ hx P (fun i ↦ hp _ ⟨i,rfl⟩)⟩
  · rintro _ ⟨i,rfl⟩
    rw [hs]
    exact (by decide : f₀ ≤ coreScale).trans (Nat.le_mul_of_pos_right _ (hn i))
  · intro x r
    by_cases hr : ∃ j : ℕ, 0 < j ∧ r = coreScale*j
    case neg =>
      have he : Through (Set.range U) x r = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨⟨i,rfl⟩,_,he⟩
        exact hr ⟨n i,hn i,he.symm.trans (hs i)⟩
      rw [he,Set.ncard_empty]
      exact Nat.zero_le _
    unfold expansionCost
    rw [ite_eq_left hr]
    obtain ⟨j,hj,rfl⟩ := hr
    have hp : 0 < coreScale := by decide
    rw [Nat.mul_div_cancel_left _ hp]
    have hsub : Through (Set.range U) x (coreScale*j) ⊆ U '' (↑(tests U n x j) : Set ↥H) := by
      rintro _ ⟨⟨i,rfl⟩,hx,he⟩
      exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,
        Nat.eq_of_mul_eq_mul_left hp ((hs i).symm.trans he)⟩,rfl⟩
    refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le).trans ?_)
    rw [Set.ncard_coe_finset]
    exact (hi x j hj).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)))

end

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Incidence.Rows -/
section

/-!
# The rows tested in Stage 7

We choose the disjoint lists before assigning colours, keeping the
witnesses to their lengths and adjacency. All the factor neighborhoods
and the tests for expansion belong to the same bank.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {X Y : Finset V} {x y : V}

structure Lists (G : SimpleGraph V) (Y : Finset V) where
  left : Finset V
  right : Finset V
  cover : Y = left ∪ right
  apart : Disjoint left right
  L : V → Finset V
  M : V → Finset V
  disL : (↑left : Set V).PairwiseDisjoint L
  disM : (↑right : Set V).PairwiseDisjoint M
  sizeL : ∀ v ∈ left, (L v).card = retainedQuota ∧ L v ⊆ offers G (univ \ Y) v
  sizeM : ∀ v ∈ right, (M v).card = 28*Λ ∧ M v ⊆ offers G (univ \ Y) v

lemma lists (h : FirstReserve G F Y) : Nonempty (Lists G Y) := by
  obtain ⟨L,M,he,hd,⟨J,hj,hJ⟩,⟨K,hk,hK⟩⟩ := h.lists
  exact ⟨⟨L,M,he,hd,J,K,hj,hk,hJ,hK⟩⟩

namespace Lists

variable (T : Lists G Y)

def kept := childLists T.L T.left ∪ childLists T.M T.right

lemma kept_bound : Bound T.kept (fun _ ↦ 2) := by
  have ha := child_bank T.disL (fun v hv ↦ (T.sizeL v hv).1)
    (by decide : f₀ ≤ retainedQuota) le_rfl
  have hb := child_bank T.disM (fun v hv ↦ (T.sizeM v hv).1)
    (by decide : f₀ ≤ 28*Λ) le_rfl
  exact (bank ha le_rfl).union (bank hb le_rfl)

lemma kept_outside (S : Finset V) (hs : S ∈ T.kept) : S ⊆ univ \ Y := by
  rcases hs with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · exact (T.sizeL v hv).2.trans (filter_subset _ _)
  · exact (T.sizeM v hv).2.trans (filter_subset _ _)

end Lists

structure Expansion (H : Higher G F X) where
  rows : ∀ i : ↥H.cores, Set (Finset (Vertices H.cores i))
  bound : ∀ i, Bound (rows i) expansionCost
  implies : ∀ i, ForExpansion (G.induce i.val) (rows i)

lemma expansion (H : Higher G F X) : Nonempty (Expansion H) := by
  choose L hb he using fun i ↦ expansion_bank (H.tests i)
  exact ⟨⟨L,hb,he⟩⟩

variable (R : AllReserves G x y)

abbrev lo := lowerModules R.host.levels R.host.modules
abbrev hi := upperModules R.host.levels R.host.modules

def lowFactor := spread (lo R) (fun i ↦ factorRows (R.first.factor i))
def highFactor := spread (hi R) (fun i ↦ factorRows (R.host.higher.factor i))
def inCore (H : Higher G F X) :=
  spread H.cores (fun i ↦ factorRows (H.coreFactor i))
def coreFactor := spread (hi R) (fun i ↦ inCore (R.host.higher.inside i))

structure Plan where
  low : ∀ i : ↥(lo R), Lists (G.induce i.val) (part (inc (Vertices (lo R)) i) R.first.reserve)
  high : ∀ i : ↥(hi R), Expansion (R.host.higher.inside i)

theorem plan : Nonempty (Plan R) :=
  ⟨⟨fun i ↦ Classical.choice (lists (R.first.inside i)),
     fun i ↦ Classical.choice (expansion (R.host.higher.inside i))⟩⟩

namespace Plan

variable {R} (T : Plan R)

def kept := spread (lo R) (fun i ↦ (T.low i).kept)
def expand := spread (hi R) (fun i ↦ spread _ (T.high i).rows)
def initial := allRows R.host.levels R.host.patches R.host.factor

def ordinary :=
  initial (R := R) ∪ lowFactor R ∪ highFactor R ∪ coreFactor R ∪ T.kept

def rows := T.ordinary ∪ T.expand

lemma ordinary_bound : Bound T.ordinary (fun _ ↦ 4*f + f + f + f + 2) := by
  have ha := bank (R.host.stages.bank R.host.degree) le_rfl
  have hl : Bound (lowFactor R) (fun _ ↦ f) :=
    spread_bound R.first.separate (fun i ↦ factor_bound (R.first.degree i))
  have hh : Bound (highFactor R) (fun _ ↦ f) :=
    spread_bound R.host.higher.separate (fun i ↦ factor_bound (R.host.higher.degree i))
  have hc : Bound (coreFactor R) (fun _ ↦ f) :=
    spread_bound R.host.higher.separate (fun i ↦
      spread_bound (R.host.higher.inside i).packed.disjoint (fun j ↦
        factor_bound ((R.host.higher.inside i).coreRegular j)))
  have hk : Bound T.kept (fun _ ↦ 2) :=
    spread_bound R.first.separate (fun i ↦ (T.low i).kept_bound)
  exact (((ha.union hl).union hh).union hc).union hk

lemma expansion_bound : Bound T.expand expansionCost :=
  spread_bound R.host.higher.separate (fun i ↦
    spread_bound (R.host.higher.inside i).packed.disjoint (T.high i).bound)

lemma bound : Bound T.rows (fun r ↦ 4*f + f + f + f + 2 + expansionCost r) :=
  T.ordinary_bound.union T.expansion_bound

end Plan

end

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Incidence.Tests -/
section

/-!
# Counting the colour tests

We impose every valid colour on each row. This avoids separate indices
for repeated tests. There are at most thirteen colours for a given row.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}
    {X L : Finset V} {A : Set (Finset V)} {a : ℕ → ℕ}

def labels (A : Set (Finset V)) (X L : Finset V) :=
  {w : Finset V × Colour | w.1 ∈ A ∧ Colour.Valid X L w.1 w.2}

lemma Bound.label_count (h : Bound A a) (X L : Finset V) (v : V) (r : ℕ) :
    (tests (fun i : ↥(labels A X L) ↦ i.val.1) (fun i ↦ i.val.1.card) v r).card ≤
      a r * 13 := by
  let T := tests (fun i : ↥(labels A X L) ↦ i.val.1) (fun i ↦ i.val.1.card) v r
  have hs : Subtype.val '' (↑T : Set ↥(labels A X L)) ⊆
      Through A v r ×ˢ (Set.univ : Set Colour) := by
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    exact ⟨⟨i.property.1,(mem_filter.mp ht).2,he⟩,Set.mem_univ _⟩
  have hh := Set.ncard_le_ncard hs
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset,
    Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Colour.card] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (h.load v r))

def firstLevel (R : AllReserves G x y) :=
  univ.filter (fun v ↦ R.host.levels.level v = 1)

namespace Plan

variable {R : AllReserves G x y} (T : Plan R)

def tests := labels T.rows R.available (firstLevel R)

theorem incidence (v : V) (r : ℕ) :
    (Join.Sample.tests (fun i : ↥T.tests ↦ i.val.1) (fun i ↦ i.val.1.card) v r).card ≤
      1000*f + 100*expansionCost r := by
  refine (T.bound.label_count R.available (firstLevel R) v r).trans ?_
  have : 0 < f := by decide
  omega

lemma host_row {S : Finset V} (hs : S ∈ allRows R.host.levels R.host.patches R.host.factor) :
    S ∈ T.rows := .inl (.inl (.inl (.inl (.inl hs))))

lemma low_row {S : Finset V} (hs : S ∈ lowFactor R) :
    S ∈ T.rows := .inl (.inl (.inl (.inl (.inr hs))))

lemma high_row {S : Finset V} (hs : S ∈ highFactor R) :
    S ∈ T.rows := .inl (.inl (.inl (.inr hs)))

lemma core_row {S : Finset V} (hs : S ∈ coreFactor R) :
    S ∈ T.rows := .inl (.inl (.inr hs))

lemma kept_row {S : Finset V} (hs : S ∈ T.kept) :
    S ∈ T.rows := .inl (.inr hs)

lemma expand_row {S : Finset V} (hs : S ∈ T.expand) :
    S ∈ T.rows := .inr hs

end Plan

end

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Colours.Plan -/
section

/-!
# A single assignment for all the rows in Stage 7

We count the tests at their original lengths. Every requested
colour on a row must meet the relative error for its own class.
The host estimates use the same assignment as the module estimates.
-/

namespace Chvatal.V49.Quant.Incidence.Plan

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}
    {R : AllReserves G x y} (T : Plan R)

lemma test_bound (v : V) (r : ℕ) :
    ((Join.Sample.tests (fun i : ↥T.tests ↦ i.val.1) (fun i ↦ i.val.1.card) v r).card : ℝ) ≤
      Real.exp (98 + 0.0000000005*r) := by
  refine le_trans (Nat.cast_le.mpr ((T.incidence v r).trans ?_)) (Stage.count r)
  unfold Stage.bound expansionCost coreScale
  split <;> simp [← mul_assoc]

theorem draw : ∃ Y : Colour → Finset V,
    Colour.Draw R.available (firstLevel R) T.tests Y :=
  Colour.choose (fun i ↦ i.property.2) T.test_bound

lemma hostRows : Colour.HostRows R (firstLevel R) T.tests :=
  ⟨fun _ h ↦ mem_filter.mpr ⟨mem_univ _,h⟩,fun _ hs _ hv ↦ ⟨T.host_row hs,hv⟩⟩

theorem host_conclusions {Y : Colour → Finset V}
    (h : Colour.Draw R.available (firstLevel R) T.tests Y) :
    Modules.Children G R.host.selected (Y .A₀) 5 ∧
    (∀ v, (R.host.levels.list v).card = b → b ≤ 10*(R.host.levels.list v ∩ Y .S₂).card) ∧
    ∀ D ∈ R.host.levels.patches, ∀ v ∈ D,
      let S := offers R.host.patches univ v
      6*S.card ≤ 100*(S ∩ Y .pos).card ∧
      (R.host.levels.level v = 1 →
        236*S.card ≤ 1000*(S ∩ Y .neg).card ∧ 1000*(S ∩ Y .neg).card ≤ 331*S.card ∧
        1000*(S ∩ Y .W').card ≤ 934*(S ∩ Y .neg).card) :=
  ⟨T.hostRows.children h,T.hostRows.access h,fun _ hD ↦ T.hostRows.patch h hD⟩

end

end Chvatal.V49.Quant.Incidence.Plan

end

/- Chvatal.V49.Incidence.Available -/
section

/-!
# Availability in the individual modules

The other collection of modules cannot use a vertex in this one.
Consequently the restriction of the available set is the exact
complement of the reserve chosen in the module.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}
    {D E : Set (Set V)} {R : AllReserves G x y}

lemma own (hd : D.PairwiseDisjoint id) (Y : Finset (Sigma (Vertices D)))
    (i : ↥D) (v : Vertices D i) :
    v.val ∈ Y.image (place hd) ↔ v ∈ part (inc _ i) Y := by
  rw [mem_part]
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    have hh : z = inc (Vertices D) i v := (place hd).injective he
    exact hh ▸ hz
  · exact fun h ↦ mem_image_of_mem _ h

lemma other (hD : D ⊆ R.host.modules) (hE : E ⊆ R.host.modules)
    (hne : Disjoint D E) (hd : D.PairwiseDisjoint id) (Y : Finset (Sigma (Vertices D)))
    (i : ↥E) (v : Vertices E i) : v.val ∉ Y.image (place hd) := by
  intro h
  obtain ⟨⟨j,z⟩,_,he⟩ := mem_image.mp h
  have hn : j.val ≠ i.val := fun e ↦ Set.disjoint_left.mp hne j.property (e.symm ▸ i.property)
  change z.val = v.val at he
  exact Set.disjoint_left.mp (R.host.packed.disjoint (hD j.property) (hE i.property) hn)
    z.property (he.symm ▸ v.property)

variable (R)

abbrev lowReserve (i : ↥(lo R)) := part (inc (Vertices (lo R)) i) R.first.reserve
abbrev highReserve (i : ↥(hi R)) := part (inc (Vertices (hi R)) i) R.host.higher.reserve

lemma low_available (i : ↥(lo R)) (v : Vertices (lo R) i) :
    v.val ∈ R.available ↔ v ∉ lowReserve R i := by
  have hx : v.val ∉ R.host.selected := (R.host.packed.good _ i.property.1).1 v.property
  have ho := other (R := R) (D := hi R) (E := lo R) (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    R.host.packed.split_levels.2.symm R.host.higher.separate R.host.higher.reserve i v
  have he := own R.first.separate R.first.reserve i v
  simp only [AllReserves.available,Quant.available,AllReserves.plus,both,mem_sdiff,mem_univ,
    mem_union,true_and,hx,ho,or_false,false_or,he]

lemma high_available (i : ↥(hi R)) (v : Vertices (hi R) i) :
    v.val ∈ R.available ↔ v ∉ highReserve R i := by
  have hx : v.val ∉ R.host.selected := (R.host.packed.good _ i.property.1).1 v.property
  have ho := other (R := R) (D := lo R) (E := hi R) (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    R.host.packed.split_levels.2 R.first.separate R.first.reserve i v
  have he := own R.host.higher.separate R.host.higher.reserve i v
  simp only [AllReserves.available,Quant.available,AllReserves.plus,both,mem_sdiff,mem_univ,
    mem_union,true_and,hx,ho,false_or,he]

variable {R}

lemma factor_inter {U : Set V} {F : SimpleGraph ↥U} {Y : Finset ↥U} {X : Finset V}
    (h : ∀ v : ↥U, v.val ∈ X ↔ v ∉ Y) (v : ↥U) :
    ((offers F univ v).image Subtype.val ∩ X).card = (offers F (univ \ Y) v).card := by
  have he : (offers F univ v).image Subtype.val ∩ X =
      (offers F (univ \ Y) v).image Subtype.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(h z).mp hx'⟩,
        (mem_filter.mp hz).2⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ha⟩),
        (h z).mpr (mem_sdiff.mp hz).2⟩
  rw [he,card_image_of_injective _ Subtype.val_injective]

lemma low_many (S : Finset V) (hs : S ∈ lowFactor R) :
    S.card = f ∧ 995*f ≤ 1000*(S ∩ R.available).card := by
  obtain ⟨i,_,⟨v,rfl⟩,rfl⟩ := hs
  rw [card_image_of_injective _ Subtype.val_injective,factor_card (R.first.degree i),
    factor_inter (low_available R i)]
  refine ⟨rfl,module_available (R.first.degree i) ?_ v⟩
  intro x
  have hh := (R.first.inside i).factor x
  exact (Nat.mul_le_mul_right _ (by decide : 200 ≤ 1000)).trans hh

lemma high_many (S : Finset V) (hs : S ∈ highFactor R) :
    S.card = f ∧ 995*f ≤ 1000*(S ∩ R.available).card := by
  obtain ⟨i,_,⟨v,rfl⟩,rfl⟩ := hs
  rw [card_image_of_injective _ Subtype.val_injective,factor_card (R.host.higher.degree i),
    factor_inter (high_available R i)]
  exact ⟨rfl,module_available (R.host.higher.degree i)
    (R.host.higher.inside i).plus.degree_limit v⟩

lemma core_available (i : ↥(hi R)) {B : ∀ j : ↥(R.host.higher.inside i).cores,
    Set (Finset (Vertices (R.host.higher.inside i).cores j))}
    (S : Finset (Vertices (hi R) i)) (hs : S ∈ spread _ B) :
    S.image Subtype.val ⊆ R.available := by
  obtain ⟨j,U,_,rfl⟩ := hs
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  exact (high_available R i a.val).mpr
    (((R.host.higher.inside i).packed.good _ j.property).1 a.property)

end

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Incidence.Valid -/
section

/-!
# Required tests in the modules

Both module factors supply the three common tests. Higher modules
also supply the connector test. Lists in cores and the reserved
lists of the first level consist entirely of available vertices.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}
    {R : AllReserves G x y} {S : Finset V} {c : Colour}

lemma higher_level {B : ∀ i : ↥(hi R), Set (Finset (Vertices (hi R) i))}
    (hs : S ∈ spread _ B) (v : V) (hv : v ∈ S) : v ∉ firstLevel R := by
  obtain ⟨i,U,_,rfl⟩ := hs
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  intro h
  have hh := i.property.2 z.val z.property
  have he := (mem_filter.mp h).2
  omega

namespace Plan

variable (T : Plan R)

lemma common (hs : S ∈ lowFactor R ∪ highFactor R)
    (hc : c = .W' ∨ c = .A₀' ∨ c = .A₀'') : (S,c) ∈ T.tests := by
  have hu : S ∈ T.rows := hs.elim (T.low_row) (T.high_row)
  have hh := hs.elim (low_many S) (high_many S)
  have hq : c.quota ≤ 995 := by rcases hc with rfl|rfl|rfl <;> decide
  refine ⟨hu,?_,T.bound.long _ hu,?_,fun _ ↦ (by decide : 10^12 ≤ f).trans_eq hh.1.symm⟩
  · intro v _
    rcases hc with rfl|rfl|rfl <;> rfl
  · exact (Nat.mul_le_mul hq hh.1.le).trans hh.2

lemma connectors (hs : S ∈ highFactor R) : (S,.Z) ∈ T.tests := by
  have hu := T.high_row hs
  obtain ⟨he,hm⟩ := high_many S hs
  refine ⟨hu,?_,T.bound.long _ hu,?_,fun _ ↦ (by decide : 10^12 ≤ f).trans_eq he.symm⟩
  · intro v hv
    have := higher_level (R := R) hs v (mem_inter.mp hv).1
    simp [Colour.allowed,this]
  · rw [he]
    exact hm

lemma kept_available (hs : S ∈ T.kept) : S ⊆ R.available := by
  obtain ⟨i,U,hu,rfl⟩ := hs
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  exact (low_available R i z).mpr (mem_sdiff.mp ((T.low i).kept_outside _ hu hz)).2

lemma trees (hs : S ∈ T.kept) : (S,.W') ∈ T.tests := by
  have hu := T.kept_row hs
  refine ⟨hu,fun _ _ ↦ rfl,T.bound.long _ hu,?_,by simp⟩
  rw [inter_eq_left.mpr (T.kept_available hs)]
  exact Nat.mul_le_mul_right _ (by decide : 724 ≤ 1000)

lemma full (hs : S ∈ coreFactor R ∪ T.expand) :
    S ⊆ R.available ∧ ∀ v ∈ S, v ∉ firstLevel R := by
  rcases hs with hs|hs
  · refine ⟨?_,higher_level (R := R) hs⟩
    obtain ⟨i,U,hu,rfl⟩ := hs
    exact core_available (R := R) i U hu
  · refine ⟨?_,higher_level (R := R) hs⟩
    obtain ⟨i,U,hu,rfl⟩ := hs
    exact core_available (R := R) i U hu

lemma higher (hs : S ∈ coreFactor R ∪ T.expand)
    (hc : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf ∨ c = .Cf ∨ c = .A₀') :
    (S,c) ∈ T.tests := by
  have hu : S ∈ T.rows := hs.elim T.core_row T.expand_row
  obtain ⟨ha,hl⟩ := T.full hs
  refine ⟨hu,?_,T.bound.long _ hu,?_,?_⟩
  · intro v hv
    have := hl v (mem_inter.mp hv).1
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Colour.allowed,this]
  · rw [inter_eq_left.mpr ha]
    exact Nat.mul_le_mul_right _ (show c.quota ≤ 1000 from by cases c <;> decide)
  · rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end Plan

end

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Incidence.Core -/
section

/-!
# The two expansion estimates and the pivots in a higher core

We restrict the same colour assignment twice, first to a module
and then to a core. The two expansion tests use the same lists.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}
    {R : AllReserves G x y} {Y : Colour → Finset V} {c : Colour}

def pull (U : Set V) (P : Finset V) := part (X := ↥U) (Function.Embedding.subtype U) P

lemma pull_eq {U : Set V} (S : Finset ↥U) (P : Finset V) :
    (S ∩ pull U P).card = (S.image Subtype.val ∩ P).card := by
  rw [inter_comm,inter_comm _ P]
  exact old_count (W := ↥U) (Function.Embedding.subtype U) S P

namespace Plan

variable (T : Plan R) (h : Colour.Draw R.available (firstLevel R) T.tests Y)
    (i : ↥(hi R)) (j : ↥(R.host.higher.inside i).cores)

def onCore (P : Finset V) := pull j.val (pull i.val P)

include h in
lemma core_hit {S : Finset ↥j.val}
    (hs : S ∈ factorRows ((R.host.higher.inside i).coreFactor j) ∪ (T.high i).rows j)
    (hc : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf ∨ c = .Cf ∨ c = .A₀') :
    Colour.Hit c S.card (S ∩ onCore i j (Y c)).card := by
  have hm : (S.image Subtype.val).image Subtype.val ∈ coreFactor R ∪ T.expand := by
    rcases hs with hs|hs
    · exact .inl ⟨i,_,⟨j,S,hs,rfl⟩,rfl⟩
    · exact .inr ⟨i,_,⟨j,S,hs,rfl⟩,rfl⟩
  have hh := h.full (T.full hm).1 (T.higher hm hc)
  rw [card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ Subtype.val_injective] at hh
  unfold onCore
  rw [pull_eq,pull_eq]
  exact hh

include h in
lemma core_expands (hc : c = .A ∨ c = .Af) :
    Expands ((G.induce i.val).induce j.val) (onCore i j (Y c)) t := by
  apply (T.high i).implies j
  intro S hs
  have he : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf :=
    hc.imp_right (fun e ↦ .inr (.inl e))
  have hh := T.core_hit h i j (.inr hs) (c := c) (by tauto)
  exact (hh.cover he).1

include h in
lemma core_children :
    Modules.Children ((R.host.higher.inside i).coreFactor j)
      (onCore i j (Y .Bf)) (onCore i j (Y .Cf)) 2 := by
  apply core_pivots
  · intro v
    have hh := T.core_hit h i j (.inl ⟨v,rfl⟩) (c := .Cf) (by simp)
    rw [factor_card ((R.host.higher.inside i).coreRegular j)] at hh
    have he (F : SimpleGraph ↥j.val) (P : Finset ↥j.val) :
        offers F univ v ∩ P = offers F P v := by ext; simp [offers,and_comm]
    rw [he] at hh
    exact hh.final_cover.1
  · intro v
    have hh := T.core_hit h i j (.inl ⟨v,rfl⟩) (c := .Bf) (by simp)
    rw [factor_card ((R.host.higher.inside i).coreRegular j)] at hh
    have he (F : SimpleGraph ↥j.val) (P : Finset ↥j.val) :
        offers F univ v ∩ P = offers F P v := by ext; simp [offers,and_comm]
    rw [he] at hh
    exact (hh.cover (by simp)).2

end Plan

end

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Incidence.Children -/
section

/-!
# Five children for each vertex in the reserve of a module

The same proof works at both kinds of level. Pulling back the available
set gives the complement of the reserve, and the factor gives the Hall
bound from the colour count.
-/

namespace Chvatal.V49.Quant.Incidence.Plan

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}
    {R : AllReserves G x y} {Y : Colour → Finset V}
    (T : Plan R) (h : Colour.Draw R.available (firstLevel R) T.tests Y)

include h in
lemma five {U : Set V} {F : SimpleGraph ↥U} {B : Finset ↥U} (hs : F ≤ G.induce U)
    (hd : ∀ v, (F.neighborSet v).ncard = f)
    (hr : ∀ v, 200*(offers F B v).card ≤ f)
    (ha : ∀ v : ↥U, v.val ∈ R.available ↔ v ∉ B)
    (rows : ∀ v, (offers F univ v).image Subtype.val ∈ lowFactor R ∪ highFactor R) :
    Modules.Children (G.induce U) B (pull U (Y .A₀'')) 5 := by
  apply module_five hs hd hr
  intro v
  have hh := h.rows _ _ (T.common (rows v) (c := .A₀'') (by simp))
  rw [factor_inter ha,← pull_eq] at hh
  have he : offers F univ v ∩ pull U (Y .A₀'') = offers F (pull U (Y .A₀'')) v := by
    ext; simp [offers,and_comm]
  rw [he] at hh
  have hb := hh.1
  norm_num [Colour.error,Colour.p] at hb ⊢
  linarith only [hb]

include h in
theorem low_children (i : ↥(lo R)) :
    Modules.Children (G.induce i.val) (lowReserve R i) (pull i.val (Y .A₀'')) 5 := by
  refine T.five h (R.first.sub i) (R.first.degree i) ?_ (low_available R i)
    (fun v ↦ .inl ⟨i,_,⟨v,rfl⟩,rfl⟩)
  intro v
  exact (Nat.mul_le_mul_right _ (by decide : 200 ≤ 1000)).trans ((R.first.inside i).factor v)

include h in
theorem high_children (i : ↥(hi R)) :
    Modules.Children (G.induce i.val) (highReserve R i) (pull i.val (Y .A₀'')) 5 :=
  T.five h (R.host.higher.sub i) (R.host.higher.degree i)
    (R.host.higher.inside i).plus.degree_limit (high_available R i)
    (fun v ↦ .inr ⟨i,_,⟨v,rfl⟩,rfl⟩)

end Chvatal.V49.Quant.Incidence.Plan

end

/- Chvatal.V49.Incidence.Stars -/
section

/-!
# Disjoint stars in the first-level modules

Only the lists in the same family have to be disjoint.
The two Hall estimates are added after weighting them by the
reciprocals of the two quotas.
-/

namespace Chvatal.V49.Quant.Incidence

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

lemma retained_part {R W : Finset V} {L : V → Finset V} {a b d : ℕ}
    (hd : (↑R : Set V).PairwiseDisjoint L)
    (hs : ∀ v ∈ R, (L v).card = d ∧ L v ⊆ offers G (univ \ W) v)
    (hl : b * First.leaves ≤ a*d) (P : Finset V)
    (hp : ∀ v ∈ R, 3 * (L v).card ≤ 10 * (L v ∩ P).card) :
    First.Part G R P (fun v ↦ (L v : Set V)) a b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv w hw
    exact (mem_filter.mp ((hs v hv).2 hw)).2
  · intro v hv w hw hne
    exact Finset.disjoint_coe.mpr (hd hv hw hne)
  · intro v hv
    rw [Set.ncard_coe_finset,(hs v hv).1]
    exact hl
  · intro v hv
    rw [← coe_inter,Set.ncard_coe_finset,Set.ncard_coe_finset]
    exact hp v hv

variable {x y : V} {R : AllReserves G x y} {Y : Colour → Finset V}
    (T : Plan R) (h : Colour.Draw R.available (firstLevel R) T.tests Y)
    (i : ↥(lo R))

include h in
lemma Plan.retained (S : Finset ↥i.val) (hs : S ∈ (T.low i).kept) :
    3 * S.card ≤ 10 * (S ∩ pull i.val (Y .W')).card := by
  have hm : S.image Subtype.val ∈ T.kept := ⟨i,S,hs,rfl⟩
  have hh := h.full (T.kept_available hm) (T.trees hm)
  rw [card_image_of_injective _ Subtype.val_injective] at hh
  rw [pull_eq]
  exact (hh.trees (Nat.mul_le_mul_right _ (by decide)) le_rfl).1

include h in
theorem Plan.stars :
    let A : Set ↥i.val := ↑(lowReserve R i)
    let W : Set ↥i.val := ↑(pull i.val (Y .W'))
    ∃ B : A → Access.Rooted (G.induce i.val),
      (∀ a, (B a).root.val = a.val) ∧
      (Pairwise fun a b ↦ Disjoint (B a).tree.verts (B b).tree.verts) ∧
      (∀ a, (B a).tree.verts ⊆ insert a.val W) ∧
      ∀ a, (B a).leaves ⊆ W ∧ (B a).leaves.ncard = Λ := by
  let L := T.low i
  let P := pull i.val (Y .W')
  have hd : Disjoint (↑(lowReserve R i) : Set ↥i.val) (↑P : Set ↥i.val) := by
    apply Set.disjoint_left.mpr
    intro v hv hp
    exact (low_available R i v).mp (h.subset .W' (mem_filter.mp hp).2) hv
  have he : (↑(lowReserve R i) : Set ↥i.val) ⊆
      (↑L.left : Set ↥i.val) ∪ (↑L.right : Set ↥i.val) := by
    rw [← coe_union,← L.cover]
  refine First.stars_of_lists he hd
    (retained_part L.disL L.sizeL (by decide) P ?_)
    (retained_part L.disM L.sizeM (by decide) P ?_)
  · intro v hv
    exact T.retained h i _ (.inl ⟨v,hv,rfl⟩)
  · intro v hv
    exact T.retained h i _ (.inr ⟨v,hv,rfl⟩)

end Chvatal.V49.Quant.Incidence

end

/- Chvatal.V49.Maximal -/
section

/-!
# An edge-maximal obstruction to Theorem 1.2

In a maximal counterexample every missing edge already has a
Hamilton path between its ends. Consequently the obstructed pair
is an edge, and it suffices to keep that edge on a cycle.
-/

namespace Chvatal.V49

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every strict supergraph is Hamilton-connected. -/
def MaximalAtOrder (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, G < H → HamiltonConnected H

theorem MaximalAtOrder.nonedge (h : MaximalAtOrder G) (hn : 3 ≤ Fintype.card V)
    {x y : V} (hne : x ≠ y) (ha : ¬ G.Adj x y) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  have he : (G ⊔ edge x y).Adj x y :=
    .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩)
  have hs : G < G ⊔ edge x y :=
    lt_of_le_not_ge le_sup_left (fun le ↦ ha (le he))
  exact ((h _ hs).through hn he).open_added_edge

theorem extend_counterexample {t : ℕ} (ht : Tough G t) (h : ¬ HamiltonConnected G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Tough H t ∧ ¬ HamiltonConnected H ∧ MaximalAtOrder H := by
  let T : Set (SimpleGraph V) := {H | G ≤ H ∧ ¬ HamiltonConnected H}
  obtain ⟨H,⟨hs,hb⟩,hm⟩ := T.toFinite.exists_maximal ⟨G,le_rfl,h⟩
  refine ⟨H,hs,ht.supergraph hs,hb,?_⟩
  intro K hk
  by_contra hn
  exact hk.not_ge (hm ⟨hs.trans hk.le,hn⟩ hk.le)

theorem maximal_iff :
    Theorem_1_2.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        Host G (10^52) → MaximalAtOrder G →
        2 * 10^52 * (10^52 + 1) ≤ Nat.card V →
        (∃ I : Set V, G.IsIndepSet I ∧ 2 * 10^52 ≤ I.ncard) →
        ∀ x y, G.Adj x y → Through G x y := by
  constructor
  · intro h V _ _ G ht _ ho hi x y he
    have hn : 3 ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      exact le_trans (by norm_num) ho
    exact ((numerical_iff.mp h) G ht ho hi).through hn he
  intro build V _ _ G hn ht
  by_contra hh
  obtain ⟨H,_,hH,hb,hm⟩ := extend_counterexample ht hh
  have htop : H ≠ ⊤ := by
    rintro rfl
    exact hb (hamiltonConnected_top hn)
  have hhost := host_of_tough (by norm_num : 0 < 10^52) hH htop
  have ho : 2 * 10^52 * (10^52 + 1) ≤ Nat.card V :=
    le_of_not_gt (fun hl ↦ hb (numerical_of_order hn hH hl))
  obtain ⟨I,hI,hi⟩ := obstruction (by norm_num : 0 < 10^52) hH hb
  apply hb
  intro x y he
  by_cases ha : H.Adj x y
  · obtain ⟨p,hp,_⟩ := (build H hhost hm ho ⟨I,hI,hi⟩ x y ha).open_edge
    exact ⟨p,hp⟩
  exact hm.nonedge hn he ha

end Chvatal.V49

end

/- Chvatal.V49.Numerical -/
section

/-!
# The numerical construction through the simultaneous colour choice

The first result has the exact toughness hypothesis of Theorem 1.2.
It supplies the level structure, reserves and one simultaneous assignment
for the prescribed endpoints. The final equivalence records the remaining
cycle problem. It does not assert that a cycle has been constructed.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

structure Prepared (G : SimpleGraph V) (x y : V) where
  reserves : AllReserves G x y
  plan : Incidence.Plan reserves
  classes : Colour → Finset V
  draw : Colour.Draw reserves.available (Incidence.firstLevel reserves) plan.tests classes

/-- The order bound here follows from toughness for every noncomplete host. -/
theorem prepare (ht : Tough G (10^52)) (ho : 10^52+1 ≤ Nat.card V) (x y : V) :
    Nonempty (Prepared G x y) := by
  obtain ⟨R⟩ := all_reserves ht ho x y
  obtain ⟨T⟩ := Incidence.plan R
  obtain ⟨Y,hY⟩ := T.draw
  exact ⟨⟨R,T,Y,hY⟩⟩

namespace Prepared

variable (P : Prepared G x y)

theorem host_children :
    Modules.Children G P.reserves.host.selected (P.classes .A₀) 5 :=
  (P.plan.host_conclusions P.draw).1

theorem cores (i : ↥(Incidence.hi P.reserves))
    (j : ↥(P.reserves.host.higher.inside i).cores) :
    Expands ((G.induce i.val).induce j.val) (Incidence.Plan.onCore i j (P.classes .A)) t ∧
    Expands ((G.induce i.val).induce j.val) (Incidence.Plan.onCore i j (P.classes .Af)) t ∧
    Modules.Children ((P.reserves.host.higher.inside i).coreFactor j)
      (Incidence.Plan.onCore i j (P.classes .Bf)) (Incidence.Plan.onCore i j (P.classes .Cf)) 2 :=
  ⟨P.plan.core_expands P.draw i j (.inl rfl),P.plan.core_expands P.draw i j (.inr rfl),
    P.plan.core_children P.draw i j⟩

theorem stars (i : ↥(Incidence.lo P.reserves)) :
    let A : Set ↥i.val := ↑(Incidence.lowReserve P.reserves i)
    let W : Set ↥i.val := ↑(Incidence.pull i.val (P.classes .W'))
    ∃ B : A → Access.Rooted (G.induce i.val),
      (∀ a, (B a).root.val = a.val) ∧
      (Pairwise fun a b ↦ Disjoint (B a).tree.verts (B b).tree.verts) ∧
      (∀ a, (B a).tree.verts ⊆ insert a.val W) ∧
      ∀ a, (B a).leaves ⊆ W ∧ (B a).leaves.ncard = Λ :=
  P.plan.stars P.draw i

theorem low_children (i : ↥(Incidence.lo P.reserves)) :
    Modules.Children (G.induce i.val) (Incidence.lowReserve P.reserves i)
      (Incidence.pull i.val (P.classes .A₀'')) 5 :=
  P.plan.low_children P.draw i

theorem high_children (i : ↥(Incidence.hi P.reserves)) :
    Modules.Children (G.induce i.val) (Incidence.highReserve P.reserves i)
      (Incidence.pull i.val (P.classes .A₀'')) 5 :=
  P.plan.high_children P.draw i

end Prepared

theorem remaining_iff :
    Theorem_1_2.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        Chvatal.Host G (10^52) → MaximalAtOrder G →
        2 * 10^52 * (10^52 + 1) ≤ Nat.card V →
        (∃ I : Set V, G.IsIndepSet I ∧ 2 * 10^52 ≤ I.ncard) →
        ∀ x y, G.Adj x y → ∀ _ : Prepared G x y, V49.Through G x y := by
  rw [maximal_iff]
  constructor
  · intro h V _ _ G ht hm ho hi x y he _
    exact h G ht hm ho hi x y he
  intro h V _ _ G ht hm ho hi x y he
  obtain ⟨P⟩ := prepare ht.tough (le_trans (by norm_num) ho) x y
  exact h G ht hm ho hi x y he P

end

end Chvatal.V49.Quant

end
