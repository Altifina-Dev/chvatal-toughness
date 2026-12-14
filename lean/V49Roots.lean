import Chvatal.Strands.Balls
import Chvatal.Strands.Hall
import Chvatal.Strands.Positions
import Chvatal.Strands.Quota
import Chvatal.Strands.Targets
import V49Ten

/- Chvatal.V49.Roots.Parameters -/
section

/-!
# Numerical requirements for the strand construction

The quota parameter is s squared. This allows an integer input to
the short-cover theorem even when the four-hundredth root of m is
not an integer. The number of reserved pivots per moving end is a
round integer chosen below the capacity of the thinned lists.
-/

namespace Chvatal.V49.Roots

open Quant Chvatal.Cells

noncomputable section

def rounds (s : ℕ) := ⌈1.72 * ell t s⌉₊
def depth (s : ℕ) := ⌊0.015 * ell t s⌋₊
def width (m : ℕ) := 2 * ⌈(m:ℝ)^(0.0026:ℝ)⌉₊
def d : ℕ := 50000000000000000

structure Scale (m s : ℕ) : Prop where
  large : t^1000 ≤ s^2
  quota : (s^2)^14 ≤ m^14
  length : 4 * ⌈Real.sqrt (s^2:ℕ)⌉₊ ≤ width m
  parents : depth s + 1 ≤ 2 * Fast.rotationDepth (s^2)
  leaves : (s:ℝ)^(0.0035:ℝ) ≤ ((600000 ^ depth s : ℕ) : ℝ)
  volume : (28*(t:ℝ)+3)^(2*rounds s+2) ≤ (s:ℝ)^(3.74:ℝ)
  room : ((d:ℝ)+1) * (s:ℝ)^(3.74:ℝ) ≤ ((m^14 : ℕ) : ℝ)
  growth : (4:ℝ)^rounds s * (s:ℝ)^(1.53:ℝ) ≤ (d:ℝ)^rounds s

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.ScaleTree -/
section

/-!
# Scales for the strands and their rooted trees

Using the integer parameter s squared for the quota gives a
square-root radius of exactly s. The remaining factor of s to
the power 0.04 pays for the constant in the length bound. The
rotation depth at this quota covers all parents of the trees.
-/

namespace Chvatal.V49.Roots

open Quant Chvatal.Cells

noncomputable section

variable {m s : ℕ}

private lemma lower_power (a n : ℕ) (hn : n ≠ 0) : a ≤ a^n := Nat.le_self_pow hn a

lemma base_le (hs : t^60000 ≤ s) : t ≤ s :=
  le_trans (lower_power t 60000 (by decide)) hs

lemma one_le (hs : t^60000 ≤ s) : 1 ≤ s := (by decide : 1 ≤ t).trans (base_le hs)

lemma log_large (hs : t^60000 ≤ s) : 60000 ≤ ell t s := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num [t] : 1 < (t:ℝ))).mp
  rw [ell_power (by decide) (one_le hs),show (60000:ℝ) = ↑(60000:ℕ) by norm_num,
    Real.rpow_natCast]
  exact_mod_cast hs

lemma quota_lower (hs : t^60000 ≤ s) : t^1000 ≤ s^2 := by
  have hh (a i j : ℕ) (ha : 0 < a) (h : i ≤ j) : a^i ≤ a^j :=
    Nat.pow_le_pow_right ha h
  exact le_trans (hh t 1000 60000 (by decide) (by decide)) (hs.trans (lower_power s 2 (by decide)))

lemma scale_power {i : ℕ} (hs : t^60000 ≤ s) (hm : s^400 ≤ m) (hi : i ≤ 400) : s^i ≤ m := by
  have h (a b : ℕ) (ha : 0 < a) (hh : i ≤ b) : a^i ≤ a^b := Nat.pow_le_pow_right ha hh
  exact le_trans (h s 400 (one_le hs) hi) hm

lemma quota_upper (hs : t^60000 ≤ s) (hm : s^400 ≤ m) : (s^2)^14 ≤ m^14 :=
  Nat.pow_le_pow_left (scale_power hs hm (by decide)) _

lemma strand_length (hs : t^60000 ≤ s) (hm : s^400 ≤ m) :
    4 * ⌈Real.sqrt (s^2:ℕ)⌉₊ ≤ width m := by
  have h : (2:ℝ) ≤ (s:ℝ)^(0.04:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg s),
      show (0.04:ℝ)*↑(25:ℕ) = 1 by norm_num,Real.rpow_one]
    exact_mod_cast (by decide : 2^25 ≤ t).trans (base_le hs)
  have he : (s:ℝ)^400 ≤ m := by exact_mod_cast hm
  have h₁ := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 0.0026)
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (one_le hs)
  rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,
    show (↑(400:ℕ):ℝ)*0.0026 = 1+0.04 by norm_num,Real.rpow_add hp,Real.rpow_one] at h₁
  have hh : 2*s ≤ ⌈(m:ℝ)^(0.0026:ℝ)⌉₊ := by
    exact_mod_cast (show 2*(s:ℝ) ≤ ↑⌈(m:ℝ)^(0.0026:ℝ)⌉₊ by
      linarith only [mul_le_mul_of_nonneg_left h hp.le,h₁,Nat.le_ceil ((m:ℝ)^(0.0026:ℝ))])
  unfold width
  rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg s),Nat.ceil_natCast]
  exact le_trans (by rw [← mul_assoc]; exact le_rfl) (Nat.mul_le_mul_left 2 hh)

lemma parent_depth (hs : t^60000 ≤ s) :
    depth s + 1 ≤ 2 * Fast.rotationDepth (s^2) := by
  have he : ell t s * ↑(2:ℕ) ≤ ell t (s^2) := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num [t] : 1 < (t:ℝ))).mp
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg t),ell_power (by decide) (one_le hs),
      ell_power (by decide) (one_le_pow₀ (one_le hs)),Nat.cast_pow]
  have h₁ : (depth s:ℝ) ≤ 0.015 * ell t s :=
    Nat.floor_le (by linarith only [log_large hs])
  have h₂ : 0.045 * ell t (s^2) < (Fast.rotationDepth (s^2):ℝ) + 1 := Nat.lt_floor_add_one _
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast at he ⊢
  linarith only [he,h₁,h₂,log_large hs]

lemma leaf_count (hs : t^60000 ≤ s) :
    (s:ℝ)^(0.0035:ℝ) ≤ ((600000 ^ depth s : ℕ) : ℝ) := by
  have h : (t:ℝ)^(0.25:ℝ) ≤ 600000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
      show (0.25:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num [t]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h _)
  rw [← ell_power (by decide : 1 < t) (one_le hs),← Real.rpow_mul (Nat.cast_nonneg t),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg t)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num [t])
  have hh : 0.015 * ell t s < (depth s:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [hh,log_large hs]

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.Scale -/
section

/-!
# Numerical bounds on the possible activations

The rounded rotation count must be short enough that all moves stay
in a ball of volume at most s to the power 3.74. The same count must
give at least s to the power 1.53 distinct positions, despite losing
a factor of four in every round.
-/

namespace Chvatal.V49.Roots

open Quant Chvatal.Cells

noncomputable section

variable {s m : ℕ}

lemma volume_step : 28*(t:ℝ) + 3 ≤ (t:ℝ)^(1.085:ℝ) := by
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  have h : (29:ℝ) ≤ (t:ℝ)^(1/12:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
      show (1/12:ℝ)*↑(12:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num [t]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ht (by norm_num :
    (1:ℝ) + 1/12 ≤ 1.085))
  rw [Real.rpow_add (zero_lt_one.trans_le ht),Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  norm_num [t]

lemma activation_volume (hs : t^60000 ≤ s) :
    (28*(t:ℝ)+3)^(2*rounds s+2) ≤ (s:ℝ)^(3.74:ℝ) := by
  have hj : (rounds s:ℝ) < 1.72 * ell t s + 1 :=
    Nat.ceil_lt_add_one (by linarith only [log_large hs])
  refine (pow_le_pow_left₀ (by positivity) volume_step _).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),← ell_power (by decide : 1 < t) (one_le hs),
    ← Real.rpow_mul (Nat.cast_nonneg t)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num [t])
  push_cast
  linarith only [hj,log_large hs]

lemma activation_room (hs : t^60000 ≤ s) (hm : s^400 ≤ m) :
    ((d:ℝ)+1) * (s:ℝ)^(3.74:ℝ) ≤ ((m^14 : ℕ) : ℝ) := by
  have hd : (d:ℝ)+1 ≤ s := by exact_mod_cast (by decide : d+1 ≤ t).trans (base_le hs)
  have he : 1 ≤ (s:ℝ) := by exact_mod_cast one_le hs
  have hm' : s^5 ≤ m^14 :=
    le_trans (scale_power hs hm (by decide))
      (Nat.le_self_pow (by decide) _)
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  refine le_trans ?_ (Nat.cast_le.mpr hm')
  rw [Nat.cast_pow,pow_succ',show (s:ℝ)^4 = (s:ℝ)^(↑(4:ℕ):ℝ) from (Real.rpow_natCast _ _).symm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le he (by norm_num))
    (Nat.cast_nonneg s)

private lemma position_step : 4 * (t:ℝ)^(0.89:ℝ) ≤ d := by
  rw [mul_comm,← le_div_iff₀ (by norm_num)]
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
    show (0.89:ℝ)*↑(100:ℕ) = ↑(89:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [t,d]

lemma position_growth (hs : t^60000 ≤ s) :
    (4:ℝ)^rounds s * (s:ℝ)^(1.53:ℝ) ≤ (d:ℝ)^rounds s := by
  have h : (s:ℝ)^(1.53:ℝ) ≤ ((t:ℝ)^(0.89:ℝ))^rounds s := by
    rw [← ell_power (by decide : 1 < t) (one_le hs),← Real.rpow_mul (Nat.cast_nonneg t),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg t)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num [t])
    have hh : 1.72 * ell t s ≤ (rounds s:ℝ) := Nat.le_ceil _
    linarith only [hh,log_large hs]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) position_step _

theorem scale (hs : t^60000 ≤ s) (hm : s^400 ≤ m) : Scale m s :=
  ⟨quota_lower hs,quota_upper hs hm,strand_length hs hm,parent_depth hs,leaf_count hs,
    activation_volume hs,activation_room hs hm,position_growth hs⟩

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.Index -/
section

/-!
# Relating the numerical bounds to the general strand interface

The existing plan uses a single integer parameter for both its lower
bound on positions and its upper bound on incidence. An eighth root
of s suffices for those fields. Separate estimates retain the stronger
numerical bounds for the same choices of positions and activations.
-/

namespace Chvatal.V49.Roots

open SimpleGraph Quant

noncomputable section

def indexScale (s : ℕ) := ⌈(s:ℝ)^(0.125:ℝ)⌉₊

variable {m s : ℕ}

lemma index_lower (hs : t^60000 ≤ s) :
    (s:ℝ)^(3.74:ℝ) ≤ ((indexScale s ^ 120 : ℕ) : ℝ) := by
  have he : 1 ≤ (s:ℝ) := by exact_mod_cast one_le hs
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (show (s:ℝ)^(0.125:ℝ) ≤ indexScale s from Nat.le_ceil _) _)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg s)]
  exact Real.rpow_le_rpow_of_exponent_le he (by norm_num)

lemma index_upper (hs : t^60000 ≤ s) :
    ((indexScale s ^ 8 : ℕ) : ℝ) ≤ (s:ℝ)^(1.53:ℝ) := by
  have he : 1 ≤ (s:ℝ) := by exact_mod_cast one_le hs
  have hp := zero_lt_one.trans_le he
  have h : (indexScale s : ℝ) ≤ 2 * (s:ℝ)^(0.125:ℝ) := by
    refine le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ (s:ℝ)^(0.125:ℝ))).le ?_
    linarith only [Real.one_le_rpow he (by norm_num : (0:ℝ) ≤ 0.125)]
  have h₀ : (2:ℝ)^8 ≤ (s:ℝ)^(0.5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,show (0.5:ℝ)*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]
    exact_mod_cast (by decide : ((2:ℕ)^8)^2 ≤ t).trans (base_le hs)
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le he (by norm_num)

lemma load_index : 28*(t:ℝ) ≤ ((28*t:ℕ):ℝ)^(1.001:ℝ) := by
  have h : 1 ≤ ((28*t:ℕ):ℝ) := by norm_num [t]
  have hs := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ) ≤ 1.001)
  rw [Real.rpow_one] at hs
  exact_mod_cast hs

variable {V : Type*} {G F : SimpleGraph V} {A W : Set V}

structure Prepared (G F : SimpleGraph V) (A W : Set V) (m s : ℕ) where
  plan : Strands.Plan G F A W (width m) (28*t) (indexScale s) (rounds s) (600000^depth s)
  load : ∀ x, ({v | plan.contact v = x}.ncard : ℝ) ≤ 28*(t:ℝ)
  volume : ∀ x, ((MakeSwitch.ball plan.aux x (2*rounds s+2)).ncard : ℝ) ≤ (s:ℝ)^(3.74:ℝ)
  large : ∀ x, (s:ℝ)^(1.53:ℝ) ≤ ((plan.options x).ncard : ℝ)
  leaves : ∀ r, (s:ℝ)^(0.0035:ℝ) ≤ ((plan.trees.tree r).leaves.ncard : ℝ)

namespace Prepared

variable (P : Prepared G F A W m s)

lemma load_bound (x : V) : ({v | P.plan.contact v = x}.ncard : ℝ) ≤ (t:ℝ)^(1.085:ℝ) :=
  (P.load x).trans ((le_add_of_nonneg_right (by norm_num)).trans volume_step)

variable [Finite V]

lemma incidence (v : V) : ((P.plan.positions.near v).ncard : ℝ) ≤ (s:ℝ)^(3.74:ℝ) := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn Subtype.val ?_
    Subtype.val_injective.injOn)) (P.volume v)
  rintro x ⟨w,hw⟩
  exact ⟨w.reverse,by rw [Walk.length_reverse]; exact hw⟩

lemma options (x : A) : (s:ℝ)^(1.53:ℝ) ≤ ((P.plan.positions.possible x).ncard : ℝ) := by
  have sub : P.plan.options x ⊆ Subtype.val '' P.plan.positions.possible x :=
    fun z hz ↦ ⟨⟨z,(P.plan.available x hz).1⟩,hz,rfl⟩
  exact (P.large x).trans (Nat.cast_le.mpr
    ((Set.ncard_le_ncard sub).trans Set.ncard_image_le))

lemma frequency (v : V) : ({x : A | v ∈ P.plan.options x}.ncard : ℝ) ≤ (s:ℝ)^(3.74:ℝ) :=
  (Nat.cast_le.mpr (Set.ncard_le_ncard
    (show {x : A | v ∈ P.plan.options x} ⊆ P.plan.positions.near v from
      fun x h ↦ P.plan.close x ⟨v,h⟩))).trans (P.incidence v)

lemma contact_load {E : Type*} [Finite E] (e : E ↪ V) (x : A) :
    ({v | P.plan.atContact (e v) = x}.ncard : ℝ) ≤ (t:ℝ)^(1.085:ℝ) :=
  le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn e
    (fun _ h ↦ congrArg Subtype.val h) e.injective.injOn)) (P.load_bound x.val)

end Prepared

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.Routing -/
section

/-!
# Two lists in each core

Each vertex sends t arcs towards A and t towards W. The closed
neighborhood in the resulting graph has at most 28t+1 vertices.
That leaves two more places in the volume estimate for strand edges.
-/

namespace Chvatal.V49.Roots

open SimpleGraph Finset Thinning LocalHall Quant
open Strands (targets)
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {A W : Set V} {M : ℕ}

structure Routing (F : SimpleGraph V) (A W : Set V) (M : ℕ) where
  head : Trial V Bool t → V
  target : ∀ i, head i ∈ targets A W i.2.1
  factor : ∀ i, F.Adj i.1 (head i)
  degree : ∀ v, ((univ.filter fun i ↦ i.1 = v ∨ head i = v).card : ℝ) ≤ 28*(t : ℝ)
  sparse : Density Prod.fst head M 12

theorem routing (apart : Disjoint A W)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (ha : ∀ v, β * (f : ℝ) ≤ (A ∩ F.neighborSet v).ncard)
    (hw : ∀ v, β * (f : ℝ) ≤ (W ∩ F.neighborSet v).ncard)
    (hs : ∀ X : Finset V, X.card ≤ M →
      ((F.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    Nonempty (Routing F A W M) := by
  have hd : Pairwise fun i j ↦ Disjoint (targets A W i) (targets A W j) := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact apart
    · exact apart.symm
    · exact (h rfl).elim
  obtain ⟨u,hu,hv,hX⟩ := Arcs.rotation (by simp) hd
    (by intro v i; cases i; exact ha v; exact hw v) hdeg hs
  refine ⟨u,fun i ↦ (hu i).1,fun i ↦ (hu i).2,?_,?_⟩
  · intro v
    exact hv v
  · intro X hX'
    have he : {e | e.1 ∈ X ∧ u e ∈ X} =
        (↑(univ.filter fun e ↦ e.1 ∈ X ∧ u e ∈ X) : Set (Trial V Bool t)) := by ext; simp
    rw [he,Set.ncard_coe_finset]
    exact (hX X hX').trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

namespace Routing

variable (D : Routing F A W M)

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

lemma small (v) : ((D.metric.step v).card : ℝ) ≤ 28*(t : ℝ) + 1 :=
  Cells.Access.ofArcs_degree Prod.fst D.head (fun v ↦ by linarith [D.degree v]) v

def towards (b : Bool) (i : V × Fin t) := D.head (i.1, b, i.2)

lemma density (b) : Density Prod.fst (D.towards b) M 12 := by
  intro X hX
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn
    (fun i ↦ (i.1, b, i.2)) ?_ ?_)) (D.sparse X hX)
  · exact fun _ h ↦ h
  · intro a _ c _ he
    exact Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).2

end Routing

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.Pivots -/
section

/-!
# Pivots for a moving end and the enlarged metric

All pivot assignments here are local to the fixed new end. The
density bound applies to each union of tails and prospective heads.
Only the original strand edges are added to the metric.
-/

namespace Chvatal.V49.Roots.Routing

open SimpleGraph Finset Quant
open Strands (Private Linear in_ball)
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {F K : SimpleGraph V} {A W D : Set V} {M d : ℕ}
    (R : Routing F A W M)

lemma enough (small : (d+1) * D.ncard ≤ M)
    (room : 12 * (d+1 : ℝ) < t)
    (S : Set D) (Z : Set V)
    (all : ∀ a ∈ S, ∀ k, R.towards false (a.val, k) ∈ Z) : S.ncard * d ≤ Z.ncard := by
  by_contra! h
  have pos : 0 < S.ncard := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at h
    omega
  let X := Subtype.val '' S ∪ Z
  have hx : X.ncard ≤ (d+1) * S.ncard := by
    refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, add_mul, one_mul, mul_comm d]
    omega
  have hM : X.toFinset.card ≤ M := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hx.trans ((Nat.mul_le_mul_left _ (Set.ncard_le_card S)).trans small)
  let f (z : D × Fin t) := (z.1.val, z.2)
  have he : S.ncard * t ≤
      {e | e.1 ∈ X.toFinset ∧ R.towards false e ∈ X.toFinset}.ncard := by
    conv_lhs => rw [← Nat.card_fin t, ← Set.ncard_univ, ← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_
    · intro a ha
      obtain ⟨hs, _⟩ := ha
      exact ⟨Set.mem_toFinset.mpr (.inl ⟨a.1, hs, rfl⟩),
        Set.mem_toFinset.mpr (.inr (all a.1 hs a.2))⟩
    · intro a _ b _ eq
      exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  have count := (Nat.cast_le.mpr he).trans (R.density false X.toFinset hM)
  rw [← Set.ncard_eq_toFinset_card'] at count
  have bound := count.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity))
  push_cast at bound
  rw [mul_comm (S.ncard : ℝ), ← mul_assoc] at bound
  exact room.not_ge (le_of_mul_le_mul_right bound (by exact_mod_cast pos))

theorem private_pivots (small : (d+1) * D.ncard ≤ M)
    (room : 12 * (d+1 : ℝ) < t)
    (sub : R.graph ≤ K) : Nonempty (Private K D A d) := by
  let r (a : D × Fin d) (y : V) := ∃ k, R.towards false (a.1, k) = y
  have hall_bound (U : Set (D × Fin d)) : U.ncard ≤ (nextSet r U).ncard := by
    let S := Prod.fst '' U
    have hu : U ⊆ S ×ˢ (Set.univ : Set (Fin d)) := fun a ha ↦ ⟨⟨a, ha, rfl⟩, Set.mem_univ _⟩
    refine (Set.ncard_le_ncard hu).trans ?_
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
    refine R.enough small room S _ ?_
    rintro a ⟨b, hb, rfl⟩ k
    exact ⟨b, hb, k, rfl⟩
  obtain ⟨f, inj, hf⟩ := hall r hall_bound
  refine ⟨⟨f, inj⟩, ?_, ?_⟩
  · intro a
    obtain ⟨k, hk⟩ := hf a
    change f a ∈ A
    rw [← hk]
    exact R.target (a.1, false, k)
  · intro a
    obtain ⟨k, hk⟩ := hf a
    change K.Adj a.1.val (f a)
    rw [← hk]
    exact sub (R.edge (a.1, false, k))

def enlarged (B : SimpleGraph V) : Cells.Access V where
  step x := R.metric.step x ∪ (B.neighborSet x).toFinset
  refl x := mem_union_left _ (R.metric.refl x)
  symm x y h := by
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (R.metric.symm x y h)
    · exact mem_union_right _ (Set.mem_toFinset.mpr (Adj.symm (Set.mem_toFinset.mp h)))

lemma step_size {B : SimpleGraph V} (h : Linear B) (v) :
    (((R.enlarged B).step v).card : ℝ) ≤ 28*(t : ℝ)+3 := by
  change ((R.metric.step v ∪ (B.neighborSet v).toFinset).card : ℝ) ≤ _
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add, ← Set.ncard_eq_toFinset_card']
  have hb : ((B.neighborSet v).ncard : ℝ) ≤ 2 := by exact_mod_cast h v
  linarith [R.small v]

lemma enlarged_ball {B : SimpleGraph V} (h : Linear B)
    (r : ℕ) (x : V) :
    ((MakeSwitch.ball (R.graph ⊔ B) x r).ncard : ℝ) ≤ (28*(t : ℝ)+3)^r := by
  have he (u v) (e : (R.graph ⊔ B).Adj u v) : v ∈ (R.enlarged B).step u := by
    rcases e with e | e
    · exact mem_union_left _ (R.step e)
    · exact mem_union_right _ (Set.mem_toFinset.mpr e)
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (in_ball (R.enlarged B) he x r))).trans ?_
  rw [Set.ncard_coe_finset]
  exact (R.enlarged B).volume (by positivity) (R.step_size h) x r

include R in
lemma contacts :
    ∃ c : V → V, (∀ v, c v ∈ A ∧ F.Adj v (c v)) ∧
      ∀ x, ({v | c v = x}.ncard : ℝ) ≤ 28*(t : ℝ) := by
  let j (v : V) : Thinning.Trial V Bool t := (v, false, ⟨0, by decide⟩)
  refine ⟨fun v ↦ R.head (j v), fun v ↦ ⟨R.target (j v), R.factor (j v)⟩, ?_⟩
  intro x
  have hi : Function.Injective j := fun _ _ he ↦ (Prod.mk.inj he).1
  let U := Finset.univ.filter fun i ↦ i.1 = x ∨ R.head i = x
  have le : {v | R.head (j v) = x}.ncard ≤ (↑U : Set (Thinning.Trial V Bool t)).ncard :=
    Set.ncard_le_ncard_of_injOn j
      (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hv⟩) hi.injOn
  rw [Set.ncard_coe_finset] at le
  exact (Nat.cast_le.mpr le).trans (R.degree x)

end

end Chvatal.V49.Roots.Routing

end

/- Chvatal.V49.Roots.Cover -/
section

/-!
# A short cover on the first target

Each test is pulled back to the induced graph on A. This preserves
the linear bound on incidence. Counting at least one name per end
suffices even at a singleton component.
-/

namespace Chvatal.V49.Roots

open SimpleGraph LocalHall Finset Rotations
open Strands (ShortCover quotaLength map_reachable tips)
open scoped Classical

noncomputable section

universe v

variable {V : Type v} [Fintype V] {A : Set V} {G F : SimpleGraph V}
    {β γ : ℝ} {f u t M : ℕ}

def Covers (G : SimpleGraph V) (A : Set V) (u : ℕ) : Prop :=
  ∀ tests : Set (Set V), (∀ B ∈ tests, B ⊆ A ∧ B.ncard ≤ u) →
    (∀ x, {B | B ∈ tests ∧ x ∈ B}.ncard ≤ u) →
    ∃ H, ShortCover G A tests (quotaLength u) ⌊(u : ℝ) ^ (0.505 : ℝ)⌋₊ H

lemma test_covers (q : Fast.ShortQuota.{v} β γ t f u M) (sub : F ≤ G)
    (he : Expands G A t) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hs : ∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤
      γ * f * S.card) : Covers G A u := by
  intro tests size freq
  let convertTest (B : Set V) := test A B.toFinset
  let T := tests.toFinset.image convertTest
  have small : ∀ X ∈ T, X.card ≤ u := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
    refine (test_size _ _).trans ?_
    rw [← Set.ncard_eq_toFinset_card']
    exact (size B (Set.mem_toFinset.mp hB)).2
  have few (x : A) : #{X ∈ T | x ∈ X} ≤ u := by
    have hh : (↑(T.filter fun X ↦ x ∈ X) : Set (Finset A)) ⊆
        convertTest '' {B | B ∈ tests ∧ x.val ∈ B} := by
      intro X hX
      obtain ⟨hX, hx⟩ := mem_filter.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
      exact ⟨B, ⟨Set.mem_toFinset.mp hB, Set.mem_toFinset.mp ((test_mem _ _).mp hx)⟩, rfl⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hh).trans (le_trans Set.ncard_image_le (freq x.val))
  obtain ⟨N, _, _, x, H, cover, quota, short⟩ :=
    q (F := F.induce A) (H := G.induce A) (A := target A A) (P := ⊥) (d := fun _ ↦ 2) T
      (fun _ _ h ↦ sub h) bot_le (by simp) (by simp) (by simp) (by simp) (by simp)
      (restrict_expansion he Set.Subset.rfl) (fun v ↦ (restrict_degree _).trans (hdeg _))
      (fun v ↦ (hl _).trans (Nat.cast_le.mpr (restrict_lower Set.Subset.rfl v)))
      (restrict_sparse hs) small few
  let e := Function.Embedding.subtype A
  have degree (a : A) :
      ((H.map e).neighborSet (e a)).ncard + {n | x n = a}.ncard = 2 := by
    rw [neighborSet_map, Set.ncard_image_of_injective _ e.injective]
    exact cover.count a
  refine ⟨H.map e, map_induced_le cover.sub, ?_, map_acyclic e cover.acyclic, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨c, _, _, rfl, _⟩ := (map_adj e H _ _).mp hab
    exact c.property
  · intro a
    by_cases ha : a ∈ A
    · exact (Nat.le_add_right _ _).trans_eq (degree ⟨a, ha⟩)
    · rw [show (H.map e).neighborSet a = ∅ from map_empty ha, Set.ncard_empty]
      decide
  · intro a ha
    exact (Set.ncard_le_ncard (map_reachable H ⟨a, ha⟩)).trans
      (le_trans Set.ncard_image_le (short _))
  · intro B hB
    have hq := quota (convertTest B) (mem_image_of_mem _ (Set.mem_toFinset.mpr hB))
    have hh : B ∩ tips (H.map e) A ⊆
        (fun n ↦ (x n).val) '' {n | x n ∈ convertTest B} := by
      rintro a ⟨ha, ha', low⟩
      let z : A := ⟨a, ha'⟩
      have hd := degree z
      change ((H.map e).neighborSet (e z)).ncard ≤ 1 at low
      have pn : 0 < {n | x n = z}.ncard := by omega
      obtain ⟨n, hn⟩ := (Set.ncard_pos (Set.toFinite _)).mp pn
      change x n = z at hn
      refine ⟨n, ?_, congrArg Subtype.val hn⟩
      change x n ∈ convertTest B
      rw [hn]
      exact (test_mem _ _).mpr (Set.mem_toFinset.mpr ha)
    exact (Set.ncard_le_ncard hh).trans (le_trans Set.ncard_image_le (Nat.le_floor hq))

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.Tests -/
section

/-!
# Allocating the extensions and tree edges

All balls are taken before adding the strand edges. Their symmetry
bounds the incidence of the tests at each vertex by their size bound.
The chosen children in W use one reserved slot at each singleton.
-/

namespace Chvatal.V49.Roots.Routing

open SimpleGraph Quant
open Strands (Private ShortCover tips list_size Allocation in_ball)
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {F G H : SimpleGraph V} {A W : Set V}
    {M u w l q : ℕ} (R : Routing F A W M)

def test (u : ℕ) (x : V) : Set V :=
  A ∩ ↑(R.metric.ball x (Fast.pivotRadius u + 2 * Fast.rotationDepth u))

def tests (u : ℕ) := Set.range (R.test u)

lemma test_bound (hu : t^1000 ≤ u) (x) :
    (R.metric.ball x (Fast.pivotRadius u + 2 * Fast.rotationDepth u)).card ≤ u := by
  have hd (v) : ((R.metric.step v).card : ℝ) ≤ 28*(t : ℝ)+3 :=
    le_trans (R.small v) (by linarith)
  exact Nat.cast_le.mp ((R.metric.volume (by positivity) hd x _).trans (Fast.pivot_volume hu))

lemma tests_small (hu : t^1000 ≤ u) :
    ∀ B ∈ R.tests u, B ⊆ A ∧ B.ncard ≤ u := by
  rintro B ⟨x, rfl⟩
  refine ⟨Set.inter_subset_left, (Set.ncard_le_ncard Set.inter_subset_right).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact R.test_bound hu x

lemma tests_few (hu : t^1000 ≤ u) (x) :
    {B | B ∈ R.tests u ∧ x ∈ B}.ncard ≤ u := by
  let L : Set V := ↑(R.metric.ball x (Fast.pivotRadius u + 2 * Fast.rotationDepth u))
  have hs : {B | B ∈ R.tests u ∧ x ∈ B} ⊆ R.test u '' L := by
    rintro B ⟨⟨z, rfl⟩, hx⟩
    exact ⟨z, R.metric.symmetric hx.2, rfl⟩
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans ?_)
  rw [show L.ncard = _ from Set.ncard_coe_finset _]
  exact R.test_bound hu x

lemma parents (hu : t^1000 ≤ u)
    (hM : u ≤ M) (hq : (q : ℝ) ≤ (u : ℝ) ^ (0.505 : ℝ))
    (h : ShortCover G A (R.tests u) l q H) :
    Nonempty (Private R.graph (R.metric.near (tips H A) (2 * Fast.rotationDepth u))
      W (3 * 600000)) := by
  let D := R.metric.near (tips H A) (2 * Fast.rotationDepth u)
  have hc (x) : (((tips H A ∩ ↑(R.metric.ball x
      (Fast.pivotRadius u + 2 * Fast.rotationDepth u))).ncard : ℕ) : ℝ) ≤ (u : ℝ) ^ (0.505 : ℝ) := by
    refine le_trans (Nat.cast_le.mpr ?_) hq
    refine le_trans (Set.ncard_le_ncard ?_) (h.few _ (show R.test u x ∈ R.tests u from ⟨x, rfl⟩))
    exact fun _ hx ↦ ⟨⟨hx.1.1, hx.2⟩, hx.1⟩
  obtain ⟨a, ha⟩ := Fast.pivots Prod.fst (R.towards true) R.metric (tips H A) D id
    hu hM (fun x ↦ (R.small x).trans (by linarith))
    (fun e ↦ R.step (R.edge (e.1, true, e.2))) (R.density true)
    (fun y _ ↦ Nat.cast_le.mpr (list_size y t)) Set.Subset.rfl hc
  refine ⟨a, ?_, ?_⟩
  · intro i
    obtain ⟨e, _, he⟩ := (ha i).2
    rw [← he]
    exact R.target (e.1, true, e.2)
  · intro i
    obtain ⟨e, hu, he⟩ := (ha i).2
    rw [← he, ← hu]
    exact R.edge (e.1, true, e.2)

lemma allocate (hu : t^1000 ≤ u)
    (hM : u ≤ M) (hq : (q : ℝ) ≤ (u : ℝ) ^ (0.505 : ℝ))
    (hw : w+1 ≤ 2 * Fast.rotationDepth u) (sub : F ≤ G) (apart : Disjoint A W)
    (h : ShortCover G A (R.tests u) l q H) :
    Nonempty (Allocation G H R.graph A W
      (R.metric.near (tips H A) (2 * Fast.rotationDepth u)) 600000 w) := by
  obtain ⟨P⟩ := R.parents hu hM hq h
  refine ⟨P.restrict (by decide), apart, R.sub.trans sub, ?_⟩
  intro r hr z hz
  have hm := in_ball R.metric (K := R.graph) (fun _ _ ↦ R.step) r (w+1) hz
  exact ⟨r, hr, R.metric.ball_mono r hw hm⟩

end

end Chvatal.V49.Roots.Routing

end

/- Chvatal.V49.Roots.Prepare -/
section

/-!
# Strands, end trees and all local activation choices

Construct the cover and allocate private slots towards W. After
extending the singleton paths use the other lists, directed towards
A, for the rotations at each fixed end. A separate local assignment
is allowed for every choice of fixed end.
-/

namespace Chvatal.V49.Roots

open SimpleGraph Quant
open Strands (ShortCover Original Search Trace Trees tips)
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {A W : Set V} {m s : ℕ}

lemma Scale.ball_size (h : Scale m s) {n : ℕ} (hn : (n : ℝ) ≤ (s:ℝ)^(3.74:ℝ)) :
    (d+1)*n ≤ m^14 := by
  have hh := (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (d:ℝ)+1)).trans h.room
  exact_mod_cast hh

lemma Scale.many (h : Scale m s) {n : ℕ} (hn : d^rounds s ≤ 4^rounds s*n) :
    (s:ℝ)^(1.53:ℝ) ≤ n := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^rounds s)
  exact h.growth.trans (by exact_mod_cast hn)

theorem Routing.plan (R : Routing F A W (m^14)) (hs : t^60000 ≤ s) (h : Scale m s)
    (sub : F ≤ G) (apart : Disjoint A W) (covers : Covers G A (s^2)) :
    Nonempty (Prepared G F A W m s) := by
  obtain ⟨H,cov⟩ := covers (R.tests (s^2)) (R.tests_small h.large) (R.tests_few h.large)
  have hl : 1 ≤ width m := by
    have hu := Fast.scale_pos h.large
    have hp : 0 < ⌈Real.sqrt (s^2:ℕ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact (Nat.mul_pos (by decide) hp).trans_le h.length
  have cover : ShortCover G A (R.tests (s^2)) (width m) ⌊((s^2:ℕ):ℝ)^(0.505:ℝ)⌋₊ H :=
    { cov with size := fun v hv ↦ (cov.size v hv).trans (Nat.add_le_add_right h.length 1) }
  have hM : s^2 ≤ m^14 := (Nat.le_self_pow (by decide : (14:ℕ) ≠ 0) _).trans h.quota
  obtain ⟨D⟩ := R.allocate h.large hM (Nat.floor_le (by positivity)) h.parents sub apart cover
  let B := D.extensions.graph cover.support
  let U := D.extensions.used
  have original : Original G U B := D.extensions.original cover
  obtain ⟨T⟩ := D.trees cover
  obtain ⟨c,hc,load⟩ := R.contacts
  let K := R.graph ⊔ B
  have host : K ≤ G := sup_le (R.sub.trans sub) original.sub
  have size (a : V) : ((MakeSwitch.ball K a (2*rounds s+2)).ncard : ℝ) ≤ (s:ℝ)^(3.74:ℝ) :=
    (R.enlarged_ball original.linear _ a).trans h.volume
  have options (x : A) :
      ∃ P : Set V, (s:ℝ)^(1.53:ℝ) ≤ (P.ncard : ℝ) ∧
        ∀ z ∈ P, ∃ H' L, Trace G B K x.val (rounds s) z H' L := by
    obtain ⟨p⟩ := R.private_pivots (h.ball_size (size x)) (by norm_num [t,d])
      (show R.graph ≤ K from le_sup_left)
    let S : Search G B K x.val A (rounds s) d := ⟨p,by decide,le_sup_right,host,
      original.linear,original.acyclic,fun a ha ↦ original.positive a (.inl ha)⟩
    obtain ⟨P,hp,_,seq⟩ := S.positions x.property
    exact ⟨P,h.many hp,seq⟩
  choose P large seq using options
  have assigned (a : A) (z : P a) := seq a z z.property
  choose change touched run using assigned
  let trees : Trees G F (tips B U) (W \ U) (600000^depth s) :=
    ⟨T.tree,T.root,T.separate,T.inside,fun i ↦ (T.factor i).trans R.sub,T.many⟩
  have inside : U ⊆ A ∪ W := by
    rintro a (ha|⟨i,rfl⟩)
    · exact .inl ha
    · exact .inr (D.extensions.targets i)
  let plan : Strands.Plan G F A W (width m) (28*t) (indexScale s) (rounds s)
      (600000^depth s) :=
    ⟨U,Set.subset_union_left,inside,B,original,fun _ ↦ D.extensions.size cover hl,
      trees,c,hc,fun a ↦ (load a).trans load_index,K,le_sup_right,host,
      fun a ↦ Nat.cast_le.mp ((size a).trans (index_lower hs)),P,
      fun a ↦ Nat.cast_le.mp ((index_upper hs).trans (large a)),change,touched,run⟩
  exact ⟨plan,load,size,large,fun r ↦ h.leaves.trans (Nat.cast_le.mpr (trees.many r))⟩

theorem prepare (hs : t^60000 ≤ s) (hm : s^400 ≤ m)
    (sub : F ≤ G) (apart : Disjoint A W) (he : Rotations.Expands G A t)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (ha : ∀ v, β * (f : ℝ) ≤ (A ∩ F.neighborSet v).ncard)
    (hw : ∀ v, β * (f : ℝ) ≤ (W ∩ F.neighborSet v).ncard)
    (hd : ∀ X : Finset V, X.card ≤ m^14 →
      ((F.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    Nonempty (Prepared G F A W m s) := by
  obtain ⟨R⟩ := routing apart hdeg ha hw hd
  have h := scale hs hm
  exact R.plan hs h sub apart
    (test_covers (Fast.short_quota h.large h.quota) sub he hdeg ha hd)

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.ScaleInput -/
section

/-!
# The strand scale from the level size

Taking the integer part of the four-hundredth root loses nothing
in the lower bound because the required lower bound is an integer.
Only the exponents need to be compared.
-/

namespace Chvatal.V49.Roots

open Quant

noncomputable section

def scaleOf (m : ℕ) := ⌊(m:ℝ)^(1/↑(400:ℕ):ℝ)⌋₊

private lemma root_bounds (b u v k n m : ℕ) (hb : 0 < b) (hk : 0 < k)
    (he : u*v*k ≤ n) (hm : b^n ≤ m) :
    (b^u)^v ≤ ⌊(m:ℝ)^(1/k:ℝ)⌋₊ ∧ ⌊(m:ℝ)^(1/k:ℝ)⌋₊ ^ k ≤ m := by
  have hc : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  constructor
  · have hh : ((b^u)^v)^k ≤ m := by
      rw [← pow_mul,← pow_mul,← mul_assoc]
      exact (Nat.pow_le_pow_right hb he).trans hm
    have hu : (((b^u)^v:ℕ):ℝ)^k ≤ m := by exact_mod_cast hh
    have hg := Real.rpow_le_rpow (by positivity) hu (by positivity : (0:ℝ) ≤ 1/k)
    rw [← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ hc,Real.rpow_one] at hg
    exact Nat.le_floor hg
  · have hu := pow_le_pow_left₀ (by positivity)
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) (1/k:ℝ))) k
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m),div_mul_cancel₀ _ hc,Real.rpow_one] at hu
    exact_mod_cast hu

theorem scaleOf_bounds {m : ℕ} (hm : 10^(48*10^7) ≤ m) :
    t^60000 ≤ scaleOf m ∧ scaleOf m ^ 400 ≤ m := by
  unfold scaleOf t
  exact root_bounds 10 18 60000 400 (48*10^7) m (by decide) (by decide) (by decide) hm

end

end Chvatal.V49.Roots

end

/- Chvatal.V49.Roots.Strands -/
section

/-!
# Numerical strands at the level scale

The level size determines the rounding scale for all strand choices.
-/

namespace Chvatal.V49.Roots

open SimpleGraph Quant

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {A W : Set V} {m : ℕ}

theorem strands (hm : 10^(48*10^7) ≤ m)
    (sub : F ≤ G) (apart : Disjoint A W) (he : Rotations.Expands G A t)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (ha : ∀ v, β * (f : ℝ) ≤ (A ∩ F.neighborSet v).ncard)
    (hw : ∀ v, β * (f : ℝ) ≤ (W ∩ F.neighborSet v).ncard)
    (hd : ∀ X : Finset V, X.card ≤ m^14 →
      ((F.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    Nonempty (Prepared G F A W m (scaleOf m)) := by
  obtain ⟨hs,hpow⟩ := scaleOf_bounds hm
  exact prepare hs hpow sub apart he hdeg ha hw hd

end Chvatal.V49.Roots

end
