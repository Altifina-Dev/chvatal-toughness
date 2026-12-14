import Chvatal.Cells.Assignment
import Chvatal.Cells.Bernoulli
import Chvatal.Cells.Private
import Chvatal.Cells.Scales
import Chvatal.Cells.Weights
import Chvatal.Choices
import Chvatal.Cuts.Cells
import Chvatal.Strands.Chain
import Chvatal.Strands.Complete.Matching
import Chvatal.Strands.Edit
import Chvatal.Thinning.Dense
import Chvatal.Thinning.Neighbors
import Chvatal.Thinning.Selection
import Chvatal.Toughness
import Chvatal.V49.Preserve
import Chvatal.V49.Sequence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Prod

/- Chvatal.V49.CellCut.Scale -/
section

/-!
# Quantitative transfer to the graph on labels

We specialize to the cell sizes needed in the collector. Rounding
the lower size bound down is harmless because the ratio bound allows
a factor of almost two. All costs and cutoffs below are rational.
-/

namespace Chvatal.V49.CellCut

open Cuts

noncomputable section

def B : ℕ := 4 * 10^16
def Δ : ℕ := 10^19
def P : ℕ := 200000 * B
def J : ℕ := 10^24
def h : ℝ := 2000 * B
def D : ℝ := 1 / 10^28

lemma chosen : Target B Δ P J h D := by
  refine ⟨by norm_num [h,B],by norm_num [D],by norm_num [h,P,B],by decide,?_⟩
  have hh : (1:ℝ)/50 ≤ gap := by
    suffices (2:ℝ)^(-(1/16):ℝ) ≤ 49/50 by unfold gap; linarith
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (-(1/16):ℝ)*(↑(16:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
    norm_num
  rw [div_le_iff₀ gap_pos]
  exact le_trans (by norm_num [coefficient,Δ,J,h,D,P,B]) (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 1/4))

variable {b : ℕ} {p c : ℝ}

structure Scale (b : ℕ) (p : ℝ) : Prop where
  large : 10^220 ≤ b
  freq : 10^60 * (1 + Real.log b) ≤ p^2 * b

lemma Scale.cast (z : Scale b p) : (10:ℝ)^220 ≤ b := by exact_mod_cast z.large

lemma Scale.log (z : Scale b p) : 0 ≤ Real.log b :=
  Real.log_nonneg (by linarith only [z.cast])

lemma Scale.enough (z : Scale b p) : 1 ≤ D*b := by
  unfold D
  linarith only [z.cast]

lemma Scale.pos (z : Scale b p) : 0 < b := lt_of_lt_of_le (by norm_num) z.large

lemma Scale.aux (z : Scale b p) : spread P B b ≤ b^2 :=
  auxiliary (le_trans (by norm_num [P,B]) z.large)

lemma Scale.bounds (z : Scale b p) (hp : 0 < p) :
    Limits b B P D (Join.Sample.rate p/8) := by
  have hb := z.pos
  refine ⟨hb,by decide,by decide,div_pos (Join.Sample.rate_pos hp) (by norm_num),
    z.enough,z.aux,?_,?_⟩
  · rw [Real.log_mul (by norm_num [B]) (by positivity)]
    have hc := Real.log_le_sub_one_of_pos (by norm_num [B] : (0:ℝ) < 24*B)
    norm_num [B,P,Join.Sample.rate] at hc ⊢
    linarith only [hc,z.freq,z.log]
  · unfold cellFactor
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)
    norm_num [D,Join.Sample.rate]
    linarith only [hc,z.freq,z.log]

lemma Scale.ready (z : Scale b p) (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hu : c ≤ 10^160) : Ready B Δ P J b D h (Join.Sample.rate p/8) c (p^2/2) := by
  have hs : 10^10*2*J ≤ b := le_trans (by norm_num [J]) z.large
  have hh := enough_space (by decide : 0 < J) hs z.aux
  refine ⟨chosen,z.bounds hp,le_trans (by norm_num [B]) z.large,?_,hh.1,hh.2,
    by positivity,by nlinarith,?_⟩
  · rw [abs_of_nonneg hc]
    norm_num [h,B]
    linarith only [hu,z.cast]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [z.freq,z.log]

end

end Chvatal.V49.CellCut

end

/- Chvatal.V49.CellCut -/
section

/-! # The cell tests at the numerical scales of Section 8 -/

namespace Chvatal.V49.CellCut

open Cuts Join.Sample

noncomputable section

variable {b : ℕ} {p c : ℝ}

lemma Scale.tail (z : Scale b p) (hp : 0 < p) (hp' : p ≤ 1) :
    Tail b ⌊D*b⌋₊ 2 (Join.Sample.rate p) := by
  let k := ⌊D*b⌋₊
  let ν := Join.Sample.rate p
  have hv : 0 < ν := rate_pos hp
  have hv' : ν ≤ 1 := by unfold ν Join.Sample.rate; nlinarith
  have hb₀ := z.pos
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb₀
  have h₃ : 8 ≤ ν*b := by
    unfold ν Join.Sample.rate
    linarith only [z.freq,z.log]
  have h₄ : D*b ≤ 2*(k:ℝ) := by
    have hh : D*b < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold D at hh ⊢
    linarith only [hh,z.cast]
  have h₅ : 1+(2+1:ℝ)*Real.log b ≤ ν/2*k := by
    have h₆ := mul_le_mul_of_nonneg_left h₄ hv.le
    unfold D ν Join.Sample.rate at h₆
    unfold ν Join.Sample.rate
    linarith only [z.freq,z.log,h₆]
  refine ⟨?_,geometric_tail hv hv' h₃ hb₀ 2 ?_,?_⟩
  · intro j hj
    change Real.exp (-ν*j) ≤ _
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hh : (k:ℝ) ≤ j := Nat.cast_le.mpr hj
    linarith only [Real.add_one_le_exp (ν*j), mul_le_mul_of_nonneg_left hh hv.le,
      h₅,z.log]
  · push_cast
    linarith only [h₅]
  · change 1/(b:ℝ)^2 ≤ ν/8
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact h₃.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hb' (by decide)) hv.le)

theorem tests {V X : Type*} [Fintype V] [DecidableEq V] [Finite X]
    {G : SimpleGraph V} {T : SimpleGraph X} {cell : V → X} {q f : ℕ}
    (hp : 0 < p) (hp' : p ≤ 1) (hb : 10^220 ≤ b)
    (hprob : 10^60 * (1 + Real.log b) ≤ p^2 * b)
    (hT : T.Connected) (hdeg : ∀ x, (T.neighborSet x).ncard ≤ 10^19)
    (hs : Sizes cell b (4*10^16)) (hg : Power G (1/4) c)
    (hc : 0 ≤ c) (hu : c ≤ 10^160) (hi : LocalIndependence G f (b^20)) (hf : 0 < f)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hq : (400000*(4*10^16)+2)*f ≤ q) :
    ∃ W : Tests V, Bundle ⌊D*b⌋₊ (Join.Sample.rate p/4) W ∧
      (∀ M ∈ W, ∀ e ∈ M, G.Adj e.1 e.2) ∧ Events hp hp' b 2 W ∧
      ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
        (∀ M ∈ W, p^2/2 * M.card ≤ ((retain M A).card:ℝ)) → Power H 0 (1/4) := by
  have z : Scale b p := ⟨hb,hprob⟩
  have hq' : (1+100*h)*(2*f) ≤ q := by
    rw [← mul_assoc]
    norm_num [h,B] at hq ⊢
    exact_mod_cast hq
  have hk : (↑⌊D*b⌋₊ : ℝ) ≤ D*b :=
    Nat.floor_le (mul_nonneg chosen.cutoff.le (Nat.cast_nonneg _))
  obtain ⟨W,hw,he,hp₀⟩ :=
    cell_transfer (z.ready hp hp' hc hu) hT hdeg hs hg hi hf hex hq' hk
  rw [show 2*(Join.Sample.rate p/8) = Join.Sample.rate p/4 by ring] at hw
  exact ⟨W,hw,he,events hp hp' hw (z.tail hp hp'),hp₀⟩

end

end Chvatal.V49.CellCut

end

/- Chvatal.V49.Cells.Trials.Span -/
section

/-!
# Connected specifications with a distinguished edge

A minimal violation of the edge bound admits a spanning set of
edges through each one of its specified edges. Starting with that
edge saves a factor of the expected degree in the weighted count.
-/

namespace Chvatal.V49.Trials

open Finset Thinning

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (F : Frame E V)

private theorem extend {r : V} {Y : Finset V} {T : Finset E}
    (ht : F.Spans r Y T) {e : E} (he : e ∈ F.touches Y) (hn : e ∉ F.inside Y) :
    F.Spans r (insert (F.left e) (insert (F.right e) Y)) (insert e T) := by
  let Z := insert (F.left e) (insert (F.right e) Y)
  have hy : Y ⊆ Z := (subset_insert _ _).trans (subset_insert _ _)
  have hi : e ∈ F.inside Z := by simp [Z]
  have hlt : Y ⊂ Z := ⟨hy, fun h => hn (F.inside_mono h hi)⟩
  refine ⟨hy ht.root, insert_subset hi (ht.internal.trans (F.inside_mono hy)), ?_, ?_⟩
  · have := card_lt_card hlt
    change (insert e T).card < Z.card
    exact (card_insert_le _ _).trans_lt ((Nat.succ_le_of_lt ht.small).trans_lt this)
  · intro W hw hclosed
    have hs := ht.reach W hw (fun i h => hclosed i (mem_insert_of_mem h))
    have htouch : e ∈ F.touches W :=
      F.mem_touches.mpr ((F.mem_touches.mp he).imp (fun h => hs h) (fun h => hs h))
    have hc := F.mem_inside.mp (hclosed e (mem_insert_self _ _) htouch)
    exact insert_subset hc.1 (insert_subset hc.2 hs)

/-- Grow a spanning edge set by repeatedly leaving a reached subset.
The hypothesis is the absence of a nontrivial closed subset of X. -/
theorem spans_through {X : Finset V} {W : Finset E} (hi : W ⊆ F.inside X)
    (hc : ∀ Y ⊂ X, Y.Nonempty → ∃ e ∈ W, e ∈ F.touches Y ∧ e ∉ F.inside Y)
    (f : E) (hf : f ∈ W) (hne : F.left f ≠ F.right f) :
    ∃ T ⊆ W, f ∈ T ∧ F.Spans (F.left f) X T := by
  classical
  let P (Y : Finset V) := ∃ T ⊆ W, f ∈ T ∧ F.Spans (F.left f) Y T
  let U : Finset V := {F.left f,F.right f}
  have hstart : P U := by
    refine ⟨{f},singleton_subset_iff.mpr hf,mem_singleton_self _,by simp [U],?_,?_,?_⟩
    · simp [U]
    · simp [U,hne]
    · intro Y hy hc
      have hh := F.mem_inside.mp
        (hc f (mem_singleton_self _) (F.mem_touches.mpr (.inl hy)))
      exact insert_subset hh.1 (singleton_subset_iff.mpr hh.2)
  have hsub : U ⊆ X := by
    obtain ⟨hl,hr⟩ := F.mem_inside.mp (hi hf)
    exact insert_subset hl (singleton_subset_iff.mpr hr)
  have hne' : (X.powerset.filter P).Nonempty :=
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr hsub, hstart⟩⟩
  obtain ⟨Y, hY, hmax⟩ := exists_max_image _ card hne'
  obtain ⟨hy, T, ht, ht', hspan⟩ := mem_filter.mp hY
  have hsub := mem_powerset.mp hy
  by_cases he : Y = X
  · exact ⟨T, ht, ht', he ▸ hspan⟩
  obtain ⟨e, he', hy', hn⟩ := hc Y ⟨hsub, fun h => he (Subset.antisymm hsub h)⟩ ⟨_, hspan.root⟩
  let Z := insert (F.left e) (insert (F.right e) Y)
  have hZ : Z ⊆ X := by
    have hx := F.mem_inside.mp (hi he')
    exact insert_subset hx.1 (insert_subset hx.2 hsub)
  have hp : P Z := ⟨insert e T, insert_subset he' ht, mem_insert_of_mem ht', extend F hspan hy' hn⟩
  have hm := hmax Z (mem_filter.mpr ⟨mem_powerset.mpr hZ, hp⟩)
  have hlt : Y ⊂ Z := ⟨(subset_insert _ _).trans (subset_insert _ _),
    fun h => hn (F.inside_mono h (by simp [Z]))⟩
  exact (not_lt_of_ge hm (card_lt_card hlt)).elim

/-- The dense specifications to be excluded. They contain more than (u + 1)
edges per vertex and admit a small spanning witness. -/
def Dense (u M : ℕ) (W : Finset E) : Prop :=
  ∃ X : Finset V, X.card ≤ M ∧ X.Nonempty ∧ W ⊆ F.inside X ∧
    (u + 1) * X.card < W.card ∧ ∀ e ∈ W, ∃ T ⊆ W, e ∈ T ∧ F.Spans (F.left e) X T

/-- A smallest violating vertex set has a crossing edge for every cut.
Keep precisely the selected edges internal to this set. -/
theorem extract_dense (U : Finset E) (hloop : ∀ e ∈ U, F.left e ≠ F.right e)
    {u M : ℕ} (X : Finset V) (hm : X.card ≤ M)
    (hbad : (u + 1) * X.card < (U ∩ F.inside X).card) :
    ∃ W ⊆ U, Dense F u M W := by
  let P (Y : Finset V) := (u + 1) * Y.card < (U ∩ F.inside Y).card
  have hne : (X.powerset.filter P).Nonempty :=
    ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hbad⟩⟩
  obtain ⟨Y, hY, hmin⟩ := exists_min_image _ card hne
  obtain ⟨hy, hbad'⟩ := mem_filter.mp hY
  have hsub := mem_powerset.mp hy
  let W := U ∩ F.inside Y
  change (u + 1) * Y.card < W.card at hbad'
  have hn : Y.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hbad')
    exact ⟨F.left e, (F.mem_inside.mp (mem_inter.mp he).2).1⟩
  have hsmall (Z : Finset V) (hz : Z ⊂ Y) :
      (U ∩ F.inside Z).card ≤ (u + 1) * Z.card := by
    by_contra! h
    exact (not_lt_of_ge (hmin Z
      (mem_filter.mpr ⟨mem_powerset.mpr (hz.1.trans hsub), h⟩))) (card_lt_card hz)
  refine ⟨W, inter_subset_left, Y, (card_le_card hsub).trans hm, hn,
    inter_subset_right, hbad', fun e he =>
      spans_through F inter_subset_right ?_ e he (hloop _ (mem_inter.mp he).1)⟩
  intro Z hz hz'
  by_contra! hc
  have hs : W ⊆ (U ∩ F.inside Z) ∪ (U ∩ F.inside (Y \ Z)) := by
    intro e he
    have hu := (mem_inter.mp he).1
    by_cases h : e ∈ F.touches Z
    · exact mem_union_left _ (mem_inter.mpr ⟨hu, hc e he h⟩)
    · have hxy := F.mem_inside.mp (mem_inter.mp he).2
      rw [F.mem_touches, not_or] at h
      exact mem_union_right _ (mem_inter.mpr ⟨hu, F.mem_inside.mpr
        ⟨mem_sdiff.mpr ⟨hxy.1, h.1⟩, mem_sdiff.mpr ⟨hxy.2, h.2⟩⟩⟩)
  have hdiff : Y \ Z ⊂ Y := by
    obtain ⟨v, hv⟩ := hz'
    exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hz.1 hv))).2 hv⟩
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have h₁ := hsmall Z hz
  have h₂ := hsmall (Y \ Z) hdiff
  have h₃ := card_sdiff_add_card_eq_card hz.1
  have h₄ := Nat.mul_le_mul_left (u + 1) h₃.le
  rw [Nat.mul_add] at h₄
  omega

end Chvatal.V49.Trials

end

/- Chvatal.V49.Cells.Trials.Charge -/
section

/-!
# The cost of the additional specifications

We sum over all subsets by multiplying the edge weights by exp(1)/b.
With b = 3ε/u this costs at most b for each required extra edge.
The resulting bound holds uniformly in the number of vertices.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning

variable {a u : ℕ} {D b : ℝ}

def allowance : ℝ := 1 / 10^58

theorem allowance_pos : 0 < allowance := by unfold allowance; positivity

theorem exp_one_bound : Real.exp 1 ≤ 20 / 7 := by
  have hh := Real.add_one_le_exp (-(1 / 20))
  rw [Real.exp_neg] at hh
  have hb : Real.exp (1 / 20) ≤ 20 / 19 := by
    have := mul_le_mul_of_nonneg_right hh (Real.exp_pos (1 / 20)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    linarith
  have := pow_le_pow_left₀ (Real.exp_pos (1 / 20)).le hb 20
  rw [← Real.exp_nat_mul] at this
  norm_num at this
  linarith

theorem charge (ha : 2 ≤ a) (hu : 2 ≤ u) (hD : 1 ≤ D)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : a ≤ 500 → b ≤ 2 / 10^11)
    (hc : 3 * D * b ^ u ≤ 1 / 2) :
    Real.exp a * D ^ a * b ^ (u * a + 2) ≤ allowance * D ^ 2 := by
  have hd : 0 < D := zero_lt_one.trans_le hD
  have fac : Real.exp a * D ^ a * b ^ (u * a + 2) ≤ (3 * D * b ^ u) ^ a * b ^ 2 := by
    rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← show Real.exp 1 ^ a = Real.exp a by rw [← Real.exp_nat_mul,mul_one]]
    rw [← mul_assoc]
    gcongr
    linarith [exp_one_bound]
  refine fac.trans ?_
  by_cases h : a ≤ 500
  · have hh := pow_le_pow_of_le_one (show 0 ≤ 3 * D * b ^ u by positivity)
      (by linarith : 3 * D * b ^ u ≤ 1) ha
    have hu' := pow_le_pow_of_le_one hb hb' hu
    have ha' := pow_le_pow_left₀ hb (hs h) 6
    calc
      _ ≤ (3 * D * b ^ 2) ^ 2 * b ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact hh.trans (by gcongr)
      _ = 9 * b ^ 6 * D ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold allowance
        linarith only [ha']
  · calc
      _ ≤ (1 / 2 : ℝ) ^ a * 1 := by
        apply mul_le_mul (by gcongr) (pow_le_one₀ hb hb') (sq_nonneg _) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ 200 := by
        rw [mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ allowance := by norm_num [allowance]
      _ ≤ _ := le_mul_of_one_le_right allowance_pos.le (one_le_pow₀ hD)

theorem scale (hb : 0 < b) {s q : ℝ}
    (h : (Real.exp 1 / b) ^ a * s ≤ Real.exp a * q) : s ≤ b ^ a * q := by
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos (Real.exp_pos 1) hb) a)
  refine h.trans_eq ?_
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hb.ne', ← Real.exp_nat_mul,mul_one]

end Chvatal.V49.Trials

end
end

/- Chvatal.V49.Cells.Trials.Extensions -/
section

/-!
# Weighted dense extensions of a spanning set

We sum over all extra edges at once. Scaling the weights of the
spanning edges by 1/D lets us use disjoint events in a finite
product space in place of a count of ordered tree shapes.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (F : Frame E V)
    {w : E → ℝ} {M u : ℕ} {D b : ℝ}

structure Budget (u a : ℕ) (D r : ℝ) : Prop where
  bound : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (a ≤ 500 → b ≤ 2 / 10^11) ∧
    3 * D * b ^ u ≤ 1 / 2 ∧ r ≤ 0.35 * u * b * a

/-- All dense extensions of one spanning witness. -/
def extensions (u : ℕ) (X : Finset V) (T : Finset E) : Finset (Finset E) :=
  (F.inside X).powerset.filter fun W => T ⊆ W ∧ (u + 1) * X.card < W.card

private theorem extras {r : V} {X : Finset V} {T : Finset E} (h : F.Spans r X T)
    (hw : ∀ e, 0 ≤ w e) (hb : 0 < b) (hb' : b ≤ 1)
    (hsmall : ∑ e ∈ F.inside X, w e ≤ 0.35 * u * b * X.card) :
    ∑ W ∈ extensions F u X T, wt w W ≤ b ^ (u * X.card + 2) * wt w T := by
  let s := extensions F u X T
  have ht (W) (hW : W ∈ s) : T ⊆ W := (mem_filter.mp hW).2.1
  have hsub (W) (hW : W ∈ s) : W \ T ⊆ F.inside X :=
    sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hW).1)
  have hinj : Set.InjOn (fun W => W \ T) s := by
    intro W hW U hU hwu
    exact (sdiff_union_of_subset (ht W hW)).symm.trans
      ((congrArg (fun S => S ∪ T) hwu).trans (sdiff_union_of_subset (ht U hU)))
  let c := Real.exp 1 / b
  have hp : 1 ≤ c := (one_le_div hb).mpr (hb'.trans (Real.one_le_exp_iff.mpr (by norm_num)))
  have hsize (W) (hW : W ∈ s) : c ^ (u * X.card + 2) ≤ c ^ (W \ T).card := by
    have hh := (mem_filter.mp hW).2.2
    rw [Nat.add_mul,one_mul] at hh
    have := card_sdiff_add_card_eq_card (ht W hW)
    have := h.small
    exact pow_le_pow_right₀ hp (by omega)
  have hsc := scaled_sum_le hw _ s _ hsub hinj (zero_le_one.trans hp) hsize
  have hsum : ∑ W ∈ extensions F u X T, wt w W = (∑ W ∈ s, wt w (W \ T)) * wt w T := by
    rw [sum_mul]
    exact sum_congr rfl fun W hW => (prod_sdiff (ht W hW)).symm
  have hc : c * (∑ e ∈ F.inside X, w e) ≤ ((u * X.card + 2 : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans hp)).trans ?_
    have he : c * (0.35 * u * b * X.card) = (Real.exp 1 * 0.35) * ((u : ℝ) * X.card) := by
      unfold c
      field_simp
    rw [he]
    have he' : Real.exp 1 * 0.35 ≤ 1 := by linarith [exp_one_bound]
    push_cast
    exact (mul_le_of_le_one_left (by positivity) he').trans (by linarith)
  rw [hsum]
  refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg hw _)
  rw [← mul_one (b ^ _)]
  exact scale hb (hsc.trans (by simpa only [mul_one] using Real.exp_le_exp.mpr hc))

theorem extension_bound {r : V} {X : Finset V} {T : Finset E} (h : F.Spans r X T)
    (hu : 2 ≤ u) (ha : 2 ≤ X.card)
    (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D) (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ D)
    (budget : Budget u X.card D (∑ e ∈ F.inside X, w e)) :
    (∑ W ∈ extensions F u X T, wt w W) * part (fun e => w e / D) univ ≤
      allowance * D * ∑ W ∈ block (F.touches X) T, wt (fun e => w e / D) W := by
  let v := fun e => w e / D
  obtain ⟨b,hb,hb',hs,hc,hsmall⟩ := budget.bound
  have hp := lt_of_lt_of_le zero_lt_one hd
  have hv : ∀ e, 0 ≤ v e := fun e => div_nonneg (hw e) hp.le
  have hsum : ∑ e ∈ F.touches X, v e ≤ X.card := by
    unfold v
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    have hh (x) : ∑ e ∈ F.incident x, w e ≤ 2 * (D / 2) := (hi x).trans_eq (by ring)
    exact (F.weight_touches hw hh X).trans_eq (by ring)
  have he : D * wt w T ≤ D ^ X.card * wt v T := by
    have hr : w = fun e => D * v e := by
      funext e
      unfold v
      field_simp
    calc
      _ = D * wt (fun e => D * v e) T := by rw [← hr]
      _ = D ^ (T.card + 1) * wt v T := by rw [wt_scale,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd h.small) (wt_nonneg hv _)
  let B := ∑ W ∈ block (F.touches X) T, wt v W
  have hz : 0 ≤ B := sum_nonneg fun _ _ => wt_nonneg hv _
  have hx := extras F h hw hb hb' hsmall
  have hh := block_lower hv (h.internal.trans (F.inside_subset_touches X)) hsum
  apply le_of_mul_le_mul_left _ hp
  let c := b ^ (u * X.card + 2)
  calc
    _ ≤ D * ((c * wt w T) * part v univ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (part_pos hv _).le) hp.le
    _ = c * ((D * wt w T) * part v univ) := by ring
    _ ≤ c * ((D ^ X.card * wt v T) * part v univ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (part_pos hv _).le)
        (pow_nonneg hb.le _)
    _ = c * D ^ X.card * (wt v T * part v univ) := by ring
    _ ≤ c * D ^ X.card * (Real.exp X.card * B) :=
      mul_le_mul_of_nonneg_left hh (by unfold c; positivity)
    _ = (Real.exp X.card * D ^ X.card * c) * B := by ring
    _ ≤ (allowance * D ^ 2) * B := mul_le_mul_of_nonneg_right (charge ha hu hd hb.le hb' hs hc) hz
    _ = D * (allowance * D * B) := by ring

end Chvatal.V49.Trials

end
end

/- Chvatal.V49.Cells.Trials.Count -/
section

/-!
# The cost of the dense specifications using a fixed trial

First fix a single outcome of the trial. Its edge belongs to every
spanning set counted here. The blocks determined by different rooted
components are disjoint, and their union still requires that edge.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {w : E → ℝ} {M u : ℕ} {D : ℝ}

theorem pinned (hw : ∀ e, 0 ≤ w e) {s : Finset (Finset E)} {e : E}
    (hs : ∀ W ∈ s, e ∈ W) :
    ∑ W ∈ s, wt w W ≤ w e * part w univ := by
  have inj : Set.InjOn (fun W : Finset E => W.erase e) s := by
    intro W hW T hT hh
    exact (insert_erase (hs W hW)).symm.trans
      ((congrArg (insert e) hh).trans (insert_erase (hs T hT)))
  rw [part_eq_sum,mul_sum]
  refine sum_le_of_injection (fun W => mul_nonneg (hw e) (wt_nonneg hw W))
    (fun W : Finset E => W.erase e) (fun W _ => mem_powerset.mpr (subset_univ _)) inj ?_
  intro W hW
  rw [mul_comm]
  exact (prod_erase_mul _ _ (hs W hW)).symm.le

variable (F : Frame E V) [Fintype V]

theorem fixed_edge (hu : 2 ≤ u) (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ D)
    (hsmall : ∀ X : Finset V, X.card ≤ M → Budget u X.card D (∑ e ∈ F.inside X, w e))
    (e : E) (s : Finset (Finset E))
    (hs : ∀ W ∈ s, Dense F u M W ∧ e ∈ W) :
    ∑ W ∈ s, wt w W ≤ allowance * w e := by
  let roots : Finset (Finset V × Finset E) :=
    univ.filter fun p => p.1.card ≤ M ∧ e ∈ p.2 ∧ F.Spans (F.left e) p.1 p.2
  let C := fun p : Finset V × Finset E => extensions F u p.1 p.2
  let B := fun p : Finset V × Finset E => block (F.touches p.1) p.2
  have hroot (p) (hp : p ∈ roots) := (mem_filter.mp hp).2
  have hcover : ∀ W ∈ s, ∃ p ∈ roots, W ∈ C p := by
    intro W hW
    obtain ⟨⟨X,hX,_,hsub,hc,hT⟩,he⟩ := hs W hW
    obtain ⟨T,ht,he',ht'⟩ := hT e he
    exact ⟨(X,T),mem_filter.mpr ⟨mem_univ _,hX,he',ht'⟩,
      mem_filter.mpr ⟨mem_powerset.mpr hsub,ht,hc⟩⟩
  have hdis : (↑roots : Set (Finset V × Finset E)).PairwiseDisjoint B := by
    intro a ha b hb hne
    refine disjoint_left.mpr ?_
    intro W hW hW'
    obtain ⟨hx,ht⟩ := F.unique_block (hroot a ha).2.2 (hroot b hb).2.2 hW hW'
    exact hne (Prod.ext hx ht)
  let v := fun e => w e / D
  have hv : ∀ e, 0 ≤ v e := fun e => div_nonneg (hw e) (zero_le_one.trans hd)
  have hz := part_pos hv univ
  have hb : ∑ p ∈ roots, ∑ W ∈ B p, wt v W ≤ v e * part v univ := by
    rw [← sum_biUnion hdis]
    apply pinned hv
    intro W hW
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hW
    have hh := (hroot p hp).2.1
    rw [← mem_block.mp h] at hh
    exact (mem_inter.mp hh).1
  refine (sum_covered C (wt_nonneg hw) hcover).trans ?_
  apply le_of_mul_le_mul_right _ hz
  have hp := zero_lt_one.trans_le hd
  calc
    _ ≤ allowance * D * ∑ p ∈ roots, ∑ W ∈ B p, wt v W := by
      rw [sum_mul,mul_sum]
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨hx,he,ht⟩ := hroot p hp
      have ha := Nat.succ_le_succ (card_pos.mpr (show p.2.Nonempty from ⟨_,he⟩))
      exact extension_bound F ht hu (ha.trans ht.small) hw hd hi (hsmall _ hx)
    _ ≤ allowance * D * (v e * part v univ) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg allowance_pos.le hp.le)
    _ = _ := by unfold v; field_simp

theorem fixed_trial (hu : 2 ≤ u) (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ D)
    (hsmall : ∀ X : Finset V, X.card ≤ M → Budget u X.card D (∑ e ∈ F.inside X, w e))
    (trial : Finset E) (ht : ∑ e ∈ trial, w e ≤ 1.05)
    (s : Finset (Finset E))
    (hs : ∀ W ∈ s, Dense F u M W ∧ ∃ e ∈ trial, e ∈ W) :
    ∑ W ∈ s, wt w W ≤ allowance * 1.05 := by
  let C := fun e => s.filter fun W => e ∈ W
  have hh (W) (hW : W ∈ s) : ∃ e ∈ trial, W ∈ C e := by
    obtain ⟨e,he,he'⟩ := (hs W hW).2
    exact ⟨e,he,mem_filter.mpr ⟨hW,he'⟩⟩
  refine (sum_covered C (wt_nonneg hw) hh).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht allowance_pos.le)
  rw [mul_sum]
  refine sum_le_sum fun e _ => fixed_edge F hu hw hd hi hsmall e (C e) ?_
  intro W hW
  obtain ⟨hW',he⟩ := mem_filter.mp hW
  exact ⟨(hs W hW').1,he⟩

end Chvatal.V49.Trials

end
end

/- Chvatal.V49.Cells.Trials.Tails -/
section

/-!
# Degree concentration with a numerical bound

For any set of specifications we count the trials hitting that set.
The event depends only on the trials occurring in the set. The same
estimate handles both tails using the two signs of the exponent.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning LocalLemma
open scoped Classical

variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
    (D : ProductLaw (fun _ : J => A)) (E : Finset (J × A))

def hits (x : J → A) : ℝ := (draw x ∩ E).card

def deviation (d : ℝ) : Set (J → A) := {x | 0.007 * d < |hits E x - expected D E|}

theorem depends (d : ℝ) : Depends (deviation D E d) (scope E) := by
  intro x y he
  have hh : draw x ∩ E = draw y ∩ E := by
    ext e
    by_cases h : e ∈ E
    · simp [h,he e.1 (mem_image_of_mem _ h)]
    · simp [h]
  simp only [deviation,Set.mem_ofPred_eq,hits,hh]

theorem moment (z : ℝ) :
    ∑ x, D.weight x * Real.exp (z * hits E x) ≤ Real.exp ((Real.exp z - 1) * expected D E) := by
  let p (j : J) := ∑ y, if (j,y) ∈ E then D.mass j y else 0
  have hp : expected D E = ∑ j, p j := by
    have h : (univ.filter fun e => e ∈ E) = E := by ext; simp
    rw [expected,← h, sum_filter, Fintype.sum_prod_type]
  let f (j : J) (y : A) := D.mass j y * Real.exp (if (j,y) ∈ E then z else 0)
  have he (x : J → A) : D.weight x * Real.exp (z * hits E x) = ∏ j, f j (x j) := by
    simp only [f,prod_mul_distrib,ProductLaw.weight,← Real.exp_sum,hits,count_draw,
      ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have hs (j : J) : (∑ y, f j y) = (Real.exp z - 1) * p j + 1 := by
    unfold p
    rw [mul_sum,show (1 : ℝ) = ∑ y, D.mass j y from (D.total j).symm,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y _
    by_cases h : (j,y) ∈ E <;> simp [f,h,D.total]
    ring
  rw [hp,mul_sum,Real.exp_sum,sum_congr rfl (fun x _ => he x),← Fintype.prod_sum]
  refine prod_le_prod₀ ?_ (fun j _ => (hs j).trans_le (Real.add_one_le_exp _))
  exact fun j _ => sum_nonneg fun y _ => mul_nonneg (D.nonneg _ _) (Real.exp_pos _).le

theorem small_exp : Real.exp (-300) ≤ 1 / 10^118 := by
  have hx := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 10 + 1 by norm_num)
    (Real.add_one_le_exp (1 / 10)) 10
  rw [← Real.exp_nat_mul] at hx
  norm_num at hx
  have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 5 / 2 by norm_num)
    (show (5 : ℝ) / 2 ≤ Real.exp 1 by linarith) 300
  rw [← Real.exp_nat_mul] at hh
  rw [show (300 : ℕ) = 10 * 30 by decide,pow_mul] at hh
  norm_num at hh
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [hh]

theorem tail {d z : ℝ} (hd : 25 * 10^6 ≤ d) (hmean : expected D E ≤ d)
    (hz : |z| = 0.0035) :
    D.law.prob {x | 0.0035 * (0.007 * d) ≤ z * (hits E x - expected D E)} ≤ 1 / 10^118 := by
  let c := z * expected D E + 0.0035 * (0.007 * d)
  let B := {x | 0.0035 * (0.007 * d) ≤ z * (hits E x - expected D E)}
  have hm : D.law.prob B * Real.exp c ≤ ∑ x, D.weight x * Real.exp (z * hits E x) := by
    change (∑ x, if x ∈ B then D.weight x else 0) * Real.exp c ≤ _
    rw [sum_mul]
    refine sum_le_sum ?_
    intro x _
    by_cases h : x ∈ B
    · rw [ite_eq_left h]
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg x)
      apply Real.exp_le_exp.mpr
      unfold c
      change 0.0035 * (0.007 * d) ≤ z * (hits E x - expected D E) at h
      linarith only [h]
    · rw [ite_eq_right h,zero_mul]
      exact mul_nonneg (D.weight_nonneg _) (Real.exp_pos _).le
  have hh : Real.exp z - 1 - z ≤ 0.0035^2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := z) (by linarith))).2
    rwa [← sq_abs z,hz] at this
  have hp : 0 ≤ expected D E := sum_nonneg fun _ _ => D.nonneg _ _
  refine le_trans ?_ small_exp
  apply le_of_mul_le_mul_right _ (Real.exp_pos c)
  rw [← Real.exp_add]
  refine (hm.trans (moment D E z)).trans (Real.exp_le_exp.mpr ?_)
  unfold c
  linarith only [mul_le_mul_of_nonneg_right hh hp,hd,hmean]

theorem probability {d : ℝ} (hd : 25 * 10^6 ≤ d) (hmean : expected D E ≤ d) :
    D.law.prob (deviation D E d) ≤ 2 / 10^118 := by
  let event (z : ℝ) := {x | 0.0035 * (0.007 * d) ≤ z * (hits E x - expected D E)}
  let P := D.law
  let B := deviation D E d
  have h₁ : P.prob (B \ event 0.0035) ≤ P.prob (event (-0.0035)) := by
    apply P.mono
    intro x hx
    obtain ⟨hb,hn⟩ := hx
    change 0.007 * d < |hits E x - expected D E| at hb
    change ¬ 0.0035 * (0.007 * d) ≤ 0.0035 * (hits E x - expected D E) at hn
    change 0.0035 * (0.007 * d) ≤ -0.0035 * (hits E x - expected D E)
    rcases lt_abs.mp hb with hh | hh <;> linarith
  rw [P.split] at h₁
  have h₂ : P.prob (B ∩ event 0.0035) ≤ P.prob (event 0.0035) := P.mono Set.inter_subset_right
  have h₃ : P.prob (event 0.0035) ≤ 1 / 10^118 := tail D E hd hmean (by norm_num)
  have h₄ : P.prob (event (-0.0035)) ≤ 1 / 10^118 := tail D E hd hmean (by norm_num)
  change P.prob B ≤ _
  linarith only [h₁,h₂,h₃,h₄]

end Chvatal.V49.Trials

end

/-!
# Avoiding degree deviations and prescribed outcomes together

The first family has bounded scopes. The second can have long
scopes, but only fixes coordinate values. Its value has a factor
1.05 for every coordinate that must take a specified value.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning LocalLemma
open scoped Classical

variable {J A I V : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
    [Fintype I] [Fintype V] (D : ProductLaw (fun _ : J => A))

def cost (S : Finset J) (v : J → A) : ℝ :=
  (1.05 : ℝ) ^ S.card * D.law.prob (prescribed S v)

theorem simultaneous {d : ℝ} (hd : 25 * 10^6 ≤ d)
    (E : V → Finset (J × A)) (S : I → Finset J) (v : I → J → A)
    (hmean : ∀ a, expected D (E a) ≤ d)
    (hsize : ∀ a, (scope (E a)).card ≤ 10^54)
    (hfreq : ∀ j, (testsAt (fun a => scope (E a)) j).card ≤ 10^54)
    (hne : ∀ i, (S i).Nonempty)
    (hload : ∀ j, load S (fun i => cost D (S i) (v i)) j ≤ 2 / 10^58) :
    ∃ x : J → A, (∀ j, 0 < D.mass j (x j)) ∧
      (∀ a, |hits (E a) x - expected D (E a)| ≤ 0.007 * d) ∧
      ∀ i, x ∉ prescribed (S i) (v i) := by
  let c : ℝ := 1 / 10^115
  let b : ℝ := 1 / 10^57
  let y (i) := cost D (S i) (v i)
  let sc : V ⊕ I → Finset J := Sum.elim (fun a => scope (E a)) S
  let z : V ⊕ I → ℝ := Sum.elim (fun _ => c) y
  let bad : V ⊕ I → Set (J → A) := Sum.elim (fun a => deviation D (E a) d)
    (fun i => prescribed (S i) (v i))
  have hy (i) : 0 ≤ y i := mul_nonneg (by positivity) (D.law.nonneg _)
  have deps (i) : Depends (bad i) (sc i) := by
    rcases i with a | i
    · exact depends D (E a) d
    · exact prescribed_depends _ _
  have hn (i) : 0 ≤ z i := by
    rcases i with a | i
    · exact show 0 ≤ c by unfold c; positivity
    · exact hy i
  have hh (i) : z i ≤ 1 / 2 := by
    rcases i with a | i
    · exact show c ≤ 1 / 2 by norm_num [c]
    · obtain ⟨j,hj⟩ := hne i
      have hi : i ∈ testsAt S j := mem_filter.mpr ⟨mem_univ _,hj⟩
      exact (single_le_sum (f := y) (fun k _ => hy k) hi).trans ((hload j).trans (by norm_num))
  have hl (j) : load sc z j ≤ b := by
    have he : load sc z j =
        load (fun a => scope (E a)) (fun _ => c) j + load S y j := by
      simp only [load,testsAt,sum_filter,Fintype.sum_sum_type]
      rfl
    rw [he]
    have hc : load (fun a => scope (E a)) (fun _ => c) j ≤ 10^54 * c := by
      rw [load,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfreq j) (by unfold c; positivity)
    have h := add_le_add hc (hload j)
    exact h.trans (by norm_num [b,c])
  have hp (i) : D.law.prob (bad i) ≤ z i * Real.exp (-2 * ((sc i).card * b)) := by
    rcases i with a | i
    · change D.law.prob (deviation D (E a) d) ≤ c * Real.exp (-2 * ((scope (E a)).card * b))
      have hc : ((scope (E a)).card : ℝ) ≤ 10^54 := by exact_mod_cast hsize a
      have he := Real.add_one_le_exp (-2 * ((scope (E a)).card * b))
      refine (probability D (E a) hd (hmean a)).trans ?_
      unfold b at he ⊢
      unfold c
      linarith only [he,hc]
    · change D.law.prob (prescribed (S i) (v i)) ≤ cost D (S i) (v i) *
        Real.exp (-2 * ((S i).card * b))
      rw [cost,mul_comm ((1.05 : ℝ) ^ _),mul_assoc]
      refine le_mul_of_one_le_right (D.law.nonneg _) ?_
      rw [show -2 * ((S i).card * b) = (S i).card * (-2 * b) by ring,
        Real.exp_nat_mul,← mul_pow]
      exact one_le_pow₀ (by
        have := Real.add_one_le_exp (-2 * b)
        unfold b at this ⊢
        linarith only [this])
  obtain ⟨x,hx,hx'⟩ := D.supported_outcome (D.of_uniform_incidence deps hn hh hl hp)
  exact ⟨x,hx',fun a => le_of_not_gt (hx (.inl a) (mem_univ _)),
    fun i => hx (.inr i) (mem_univ _)⟩

end Chvatal.V49.Trials

end
end

/- Chvatal.V49.Cells.Trials -/
section

/-!
# Optional nonloop edges from independent trials

The active set U consists of the specifications that add an edge.
A specification outside U contributes to neither the degrees nor
the internal edge counts. The two endpoints may both be random.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning LocalLemma
open scoped Classical

variable {J A V : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
    [Fintype V] [DecidableEq V] (D : ProductLaw (fun _ : J => A))
    (F : Frame (J × A) V) (U : Finset (J × A)) {d : ℝ} {M u : ℕ}

def value (e : J × A) := if e ∈ U then 1.05 * D.mass e.1 e.2 else 0

omit [Fintype J] in
theorem nonneg (e) : 0 ≤ value D U e := by
  unfold value
  split
  · exact mul_nonneg (by norm_num) (D.nonneg _ _)
  · exact le_rfl

omit [Fintype J] in
theorem trial_sum (j : J) :
    ∑ e ∈ univ.image (fun a : A => (j,a)), value D U e ≤ 1.05 := by
  rw [sum_image (Function.Injective.injOn (fun a b h => (Prod.mk.inj h).2))]
  calc
    _ ≤ ∑ a, 1.05 * D.mass j a := by
      refine sum_le_sum ?_
      intro a _
      unfold value
      split
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (D.nonneg _ _)
    _ = _ := by rw [← mul_sum,D.total,mul_one]

omit [Fintype J] in
theorem total (E : Finset (J × A)) :
    ∑ e ∈ E, value D U e = 1.05 * expected D (U ∩ E) := by
  unfold value expected
  rw [← sum_filter,mul_sum,inter_comm]
  rfl

theorem cost_eq {W : Finset (J × A)} {x : J → A} (h : W ⊆ draw x ∩ U) :
    cost D (scope W) x = wt (value D U) W := by
  have hd := h.trans inter_subset_left
  have hi : Set.InjOn (Prod.fst : J × A → J) (↑W : Set (J × A)) := by
    intro e he f hf h₁
    exact Prod.ext h₁ (((mem_draw.mp (hd he)).symm.trans (congrArg x h₁)).trans
      (mem_draw.mp (hd hf)))
  rw [cost,D.prob_prescribed,← prod_const,← prod_mul_distrib,scope,prod_image hi]
  refine prod_congr rfl ?_
  intro e he
  rw [mem_draw.mp (hd he),value,ite_eq_left (mem_inter.mp (h he)).2]

def Bad (u M : ℕ) (W : Finset (J × A)) := (∃ x, W ⊆ draw x ∩ U) ∧ Dense F u M W

theorem select (hd : 25 * 10^6 ≤ d) (hu : 2 ≤ u)
    (hloop : ∀ e ∈ U, F.left e ≠ F.right e)
    (hmean : ∀ v, expected D (U ∩ F.incident v) ≤ d)
    (hsize : ∀ v, (scope (U ∩ F.incident v)).card ≤ 10^54)
    (hfreq : ∀ j, (testsAt (fun v => scope (U ∩ F.incident v)) j).card ≤ 10^54)
    (hsmall : ∀ X : Finset V, X.card ≤ M →
      Budget u X.card (1.05 * d) (1.05 * expected D (U ∩ F.inside X))) :
    ∃ x : J → A, (∀ j, 0 < D.mass j (x j)) ∧
      (∀ a, |hits (U ∩ F.incident a) x - expected D (U ∩ F.incident a)| ≤ 0.007 * d) ∧
      ∀ X : Finset V, X.card ≤ M → (draw x ∩ (U ∩ F.inside X)).card ≤ (u + 1) * X.card := by
  let I := {W // Bad F U u M W}
  let sc : I → Finset J := fun i => scope i.val
  choose v hv using fun i : I => i.property.1
  have hn (i : I) : (sc i).Nonempty := by
    obtain ⟨_,_,_,_,hc,_⟩ := i.property.2
    exact (card_pos.mp ((Nat.zero_le _).trans_lt hc)).image _
  have hi (a) : ∑ e ∈ F.incident a, value D U e ≤ 1.05 * d := by
    rw [total]
    exact mul_le_mul_of_nonneg_left (hmean a) (by norm_num)
  have hc (X : Finset V) (hx : X.card ≤ M) :
      Budget u X.card (1.05 * d) (∑ e ∈ F.inside X, value D U e) := by
    rw [total]
    exact hsmall X hx
  have hl (j : J) : load sc (fun i => cost D (sc i) (v i)) j ≤ 2 / 10^58 := by
    let s := (testsAt sc j).image Subtype.val
    have hs (W) (hW : W ∈ s) :
        Dense F u M W ∧ ∃ e ∈ univ.image (fun a : A => (j,a)), e ∈ W := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hW
      obtain ⟨a,ha⟩ := mem_scope.mp (show j ∈ scope i.val from (mem_filter.mp hi).2)
      exact ⟨i.property.2,(j,a),mem_image_of_mem _ (mem_univ _),ha⟩
    refine le_trans ?_ ((fixed_trial F hu (nonneg D U) (by linarith) hi hc _
      (trial_sum D U j) s hs).trans (by norm_num [allowance]))
    exact sum_le_of_injection (wt_nonneg (nonneg D U)) Subtype.val
      (fun i hi => mem_image_of_mem _ hi) Subtype.val_injective.injOn
      (fun i _ => (cost_eq D U (hv i)).le)
  obtain ⟨x,hx,hx',ha⟩ := simultaneous D hd (fun v => U ∩ F.incident v) sc v
    hmean hsize hfreq hn hl
  refine ⟨x,hx,hx',?_⟩
  intro X hX
  rw [← inter_assoc]
  by_contra! h
  obtain ⟨W,hw,hw'⟩ := extract_dense F (draw x ∩ U)
    (fun e he => hloop e (mem_inter.mp he).2) X hX h
  let i : I := ⟨W, ⟨x,hw⟩, hw'⟩
  exact ha i ((prescribed_iff ((hv i).trans inter_subset_left)).mpr (hw.trans inter_subset_left))

end Chvatal.V49.Trials

end

/-!
# The independent edge trials of Section 3.4

The scale d is an upper bound on the mean degrees. For the smaller
test sets the extra bound on the mean internal count makes the
incidence sum at a trial sufficiently small. This proof works for
every integer u ≥ 2 satisfying the numerical inequality.
-/

noncomputable section

namespace Chvatal.V49.Trials

open Finset Thinning LocalLemma
open scoped Classical

variable {d ε : ℝ} {a M u : ℕ}

theorem budget (hd : 25 * 10^6 ≤ d) (hd' : d ≤ 3 * 10^19) (hu : 2 ≤ u)
    (_he : 0 ≤ ε) (hr : d * (3 * ε / u) ^ u ≤ 0.09)
    {r : ℝ} (h : r ≤ ε * a) (h' : a ≤ 500 → r ≤ 7 / 10^12 * a) :
    Budget u a (1.05 * d) (1.05 * r) := by
  let t : ℝ := 2 / 10^11
  let z := 3 * ε / u
  have ht : 0 < t := by norm_num [t]
  have ht' : t ≤ 1 := by norm_num [t]
  have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hu₀ : (0 : ℝ) < u := by linarith
  have hd₀ : 0 < d := by linarith
  have hz' : z ≤ 1 := by
    by_contra! h
    have hh := le_mul_of_one_le_right hd₀.le (one_le_pow₀ (n := u) h.le)
    unfold z at hh
    linarith
  have hc : 3 * (1.05 * d) * t ^ u ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' hu)
      (show 0 ≤ 3 * (1.05 * d) by positivity)
    refine hh.trans ?_
    unfold t
    linarith
  have h₀ : 1.05 * ε = 0.35 * u * z := by unfold z; field_simp; ring
  by_cases ha : a ≤ 500
  · refine ⟨t,ht,ht',fun _ => le_rfl,hc,?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (h' ha) (by norm_num : (0 : ℝ) ≤ 1.05)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold t; linarith) (Nat.cast_nonneg _)
  · refine ⟨max t z,ht.trans_le (le_max_left _ _),max_le ht' hz',fun h => (ha h).elim,?_,?_⟩
    · rcases max_choice t z with h | h <;> rw [h]
      · exact hc
      · unfold z
        linarith only [hr]
    · refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1.05)) ?_
      rw [← mul_assoc,h₀]
      gcongr
      exact le_max_right _ _

variable {J A V : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
    [Fintype V] [DecidableEq V] (D : ProductLaw (fun _ : J => A))
    (F : Frame (J × A) V) (U : Finset (J × A))

/-- Each trial has a finite set of outcomes. Only specifications in
U contribute an edge, and their two endpoints are given by F. -/
theorem trials (hd : 25 * 10^6 ≤ d) (hd' : d ≤ 3 * 10^19) (hu : 2 ≤ u)
    (he : 0 ≤ ε) (hr : d * (3 * ε / u) ^ u ≤ 0.09)
    (hloop : ∀ e ∈ U, F.left e ≠ F.right e)
    (hmean : ∀ v, expected D (U ∩ F.incident v) ≤ d)
    (hsize : ∀ v, (scope (U ∩ F.incident v)).card ≤ 10^54)
    (hfreq : ∀ j, (testsAt (fun v => scope (U ∩ F.incident v)) j).card ≤ 10^54)
    (hsmall : ∀ X : Finset V, X.card ≤ M → expected D (U ∩ F.inside X) ≤ ε * X.card)
    (htiny : ∀ X : Finset V, X.card ≤ M → X.card ≤ 500 →
      expected D (U ∩ F.inside X) ≤ 7 / 10^12 * X.card) :
    ∃ x : J → A, (∀ j, 0 < D.mass j (x j)) ∧
      (∀ a, |hits (U ∩ F.incident a) x - expected D (U ∩ F.incident a)| ≤ 0.007 * d) ∧
      ∀ X : Finset V, X.card ≤ M → (draw x ∩ (U ∩ F.inside X)).card ≤ (u + 1) * X.card :=
  select D F U hd hu hloop hmean hsize hfreq
    (fun X hX => budget hd hd' hu he hr (hsmall X hX) (htiny X hX))

end Chvatal.V49.Trials

end
end

/- Chvatal.V49.Modules.Parameters -/
section

/-!
# Numerical parameters for the module construction

The real constants are exact rationals. The level thresholds use
the equality 14 · 48 = 672, so at level i ≥ 2 the fourteenth
power of the width is the previous height.
-/

namespace Chvatal.V49.Quant

noncomputable section

def t₀ : ℕ := 10^52
def f : ℕ := 2 * 10^33
def f₀ : ℕ := 10^9
def t : ℕ := 10^18
def k : ℕ := 35 * 10^7
def δ₀ : ℕ := 25 * 10^6
def β : ℝ := 1/25
def βR : ℝ := 1/(25 * k)
def γ : ℝ := 34/10^23
def θ : ℕ := 14
def q : ℕ := 40 * f
def ξ : ℝ := 4/10^8
def Λ : ℕ := 38 * 10^41

def b : ℕ := 68 * 10^10
def l₀ : ℕ := 340
def t₁ : ℕ := f
def n₀ : ℕ := 3 * f
def t₂ : ℕ := 741 * 10^44
def m₀ : ℕ := t₂ + 1
def τ₀ : ℕ := 1709 * 10^13
def ρ₀ : ℕ := 2055 * t₂
def τPlus : ℕ := 1080
def ρPlus : ℕ := 1700 * f
def τ' : ℕ := 50000

def height (i : ℕ) := 10 ^ (672 * 10^7 * 100^(i-1))
def width (i : ℕ) := 10 ^ (48 * 10^7 * 100^(i-2))

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Cells.Arcs -/
section

/-!
# Counting the possible specifications for the directed choices

Disjoint target sets ensure that the head identifies the target
set. Thus each eligible ordered pair has exactly g specifications,
one for each repetition index.
-/

noncomputable section

namespace Chvatal.V49.Arcs

open Finset SimpleGraph LocalLemma Thinning Quant
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (G : SimpleGraph V) (R : I → Set V) (g : ℕ)

def allowed : Finset (Trial V I g × V) :=
  univ.filter fun e => e.2 ∈ eligible G R e.1.1 e.1.2.1

def frame (V I : Type*) (g : ℕ) : Frame (Trial V I g × V) V := arcs Prod.fst

variable {G R g} {a D : ℝ}

omit [DecidableEq V] [DecidableEq I] in
@[simp] theorem mem_allowed {e : Trial V I g × V} :
    e ∈ allowed G R g ↔ e.2 ∈ R e.1.2.1 ∧ G.Adj e.1.1 e.2 := by
  simp [allowed,eligible]

omit [DecidableEq V] in
theorem projected {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (ha : 0 < a)
    (hl : ∀ x i, a ≤ (eligible G R x i).ncard)
    (E : Finset (Trial V I g × V)) (P : Finset (V × V))
    (hs : E ⊆ allowed G R g) (hc : ∀ e ∈ E, (e.1.1,e.2) ∈ P) :
    expected (uniformHeads G R g h) E ≤ P.card * (g * (1 / a)) := by
  let p := fun e : Trial V I g × V => ((e.1.1,e.2),e.1.2.2)
  have hc' : E.card ≤ P.card * g := by
    have hh : E.card ≤ (P ×ˢ (univ : Finset (Fin g))).card := by
      refine card_le_card_of_injOn p (fun e he => mem_product.mpr ⟨hc _ he,mem_univ _⟩) ?_
      rintro ⟨⟨x,i,r⟩,y⟩ he ⟨⟨x',j,r'⟩,y'⟩ hf hh
      simp only [p,Prod.mk.injEq] at hh
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hh
      have hij : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hd hn) (mem_allowed.mp (hs he)).1 (mem_allowed.mp (hs hf)).1
      rw [hij]
    simpa [card_product] using hh
  have hm (e : Trial V I g × V) (he : e ∈ E) :
      (uniformHeads G R g h).mass e.1 e.2 ≤ 1 / a := by
    have hh : e.2 ∈ eligible G R e.1.1 e.1.2.1 := mem_allowed.mp (hs he)
    simp only [uniformHeads,ite_eq_left hh]
    exact one_div_le_one_div_of_le ha (hl _ _)
  refine (E.sum_le_card_nsmul _ _ hm).trans ?_
  rw [nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (one_div_pos.mpr ha).le

theorem internal {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (ha : 0 < a)
    (hl : ∀ x i, a ≤ (eligible G R x i).ncard)
    (X : Finset V) :
    expected (uniformHeads G R g h) (allowed G R g ∩ (frame V I g).inside X) ≤
      (2 * g / a) * (G.induce (↑X : Set V)).edgeSet.ncard := by
  let H := G.induce (↑X : Set V)
  let P := univ.image fun d : H.Dart => (d.fst.val,d.snd.val)
  have hc : P.card ≤ 2 * H.edgeSet.ncard := by
    refine card_image_le.trans ?_
    rw [card_univ,H.dart_card_eq_twice_card_edges,H.edgeFinset_card,Set.fintypeCard_eq_ncard]
  refine (projected hd ha hl _ P inter_subset_left ?_).trans ?_
  · intro e he
    obtain ⟨ha,hi⟩ := mem_inter.mp he
    obtain ⟨hx,hy⟩ := (frame V I g).mem_inside.mp hi
    let d : H.Dart := ⟨(⟨e.1.1,hx⟩,⟨e.2,hy⟩),(mem_allowed.mp ha).2⟩
    exact mem_image.mpr ⟨d,mem_univ _,rfl⟩
  · calc
      _ ≤ (2 * (H.edgeSet.ncard : ℝ)) * (g * (1 / a)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by change _ = _ * (H.edgeSet.ncard : ℝ); ring

theorem tiny {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (ha : 0 < a)
    (hl : ∀ x i, a ≤ (eligible G R x i).ncard)
    (X : Finset V) (hx : X.card ≤ 500) :
    expected (uniformHeads G R g h) (allowed G R g ∩ (frame V I g).inside X) ≤
      500 * g / a * X.card := by
  refine (projected hd ha hl _ (X ×ˢ X) inter_subset_left ?_).trans ?_
  · intro e he
    exact mem_product.mpr ((frame V I g).mem_inside.mp (mem_inter.mp he).2)
  · rw [card_product,Nat.cast_mul]
    have hn : (X.card : ℝ) ≤ 500 := by exact_mod_cast hx
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) (by positivity)) ?_
    exact le_of_eq (by ring)

theorem degree {h : ∀ x i, 0 < (eligible G R x i).ncard}
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (ha : 0 < a)
    (hl : ∀ x i, a ≤ (eligible G R x i).ncard)
    (hdeg : ∀ v, ((G.neighborSet v).ncard : ℝ) ≤ D) (v : V) :
    expected (uniformHeads G R g h) (allowed G R g ∩ (frame V I g).incident v) ≤
      Fintype.card I * (g : ℝ) + D * (g * (1 / a)) := by
  let law := uniformHeads G R g h
  let S := (G.neighborSet v).toFinite.toFinset
  let E := allowed G R g ∩ (frame V I g).incident v
  let outE := E.filter fun e => e.1.1 = v
  let inE := E.filter fun e => ¬ e.1.1 = v
  have hout : expected law outE ≤ Fintype.card I * (g : ℝ) := by
    let C := fun k : I × Fin g => univ.image fun w : V => ((v,k),w)
    have hcover (e) (he : e ∈ outE) : ∃ k ∈ univ, e ∈ C k := by
      obtain ⟨⟨u,k⟩,w⟩ := e
      have hu : u = v := (mem_filter.mp he).2
      subst u
      exact ⟨k,mem_univ _,mem_image_of_mem _ (mem_univ w)⟩
    have hc (k : I × Fin g) : ∑ e ∈ C k, law.mass e.1 e.2 = 1 := by
      unfold C
      rw [sum_image (Function.Injective.injOn (fun a b h => (Prod.mk.inj h).2))]
      exact law.total _
    refine (sum_covered C (fun _ => law.nonneg _ _) hcover).trans ?_
    simp [hc]
  have hin : expected law inE ≤ D * (g * (1 / a)) := by
    let P := S.image fun u => (u,v)
    refine (projected hd ha hl inE P ((filter_subset _ _).trans inter_subset_left) ?_).trans ?_
    · intro e he
      obtain ⟨he,hn⟩ := mem_filter.mp he
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      have he' : e.2 = v := ((frame V I g).mem_incident.mp h₂).resolve_left hn
      refine mem_image.mpr ⟨e.1.1,(Set.Finite.mem_toFinset _).mpr ?_,by rw [he']⟩
      exact he' ▸ (mem_allowed.mp h₁).2.symm
    · have hp : (P.card : ℝ) ≤ D := by
        refine (Nat.cast_le.mpr card_image_le).trans ?_
        rw [← Set.ncard_eq_toFinset_card]
        exact hdeg _
      exact mul_le_mul_of_nonneg_right hp (by positivity)
  exact (sum_filter_add_sum_filter_not E (fun e => e.1.1 = v)
    (fun e => law.mass e.1 e.2)).symm.le.trans (add_le_add hout hin)

end Chvatal.V49.Arcs

end
end

/- Chvatal.V49.Marks.Pairs -/
section

/-!
# Sampling both ends at a connector

A trial chooses an ordered pair of distinct marks from its list.
Each such pair has mass α/(n−1), where n is the list size. The
remaining mass is put on an inactive diagonal pair.
-/

noncomputable section

namespace Chvatal.V49.Marks

open Finset Thinning LocalLemma
open scoped Classical

variable {J R : Type*} [DecidableEq R] {S : Finset R}

omit [DecidableEq R] in
theorem pairs_card (S : Finset R) :
    (S.offDiag.card : ℝ) = S.card * (S.card - 1 : ℝ) := by
  rw [offDiag_card,← Nat.mul_sub_one]
  by_cases h : 0 < S.card
  · rw [Nat.cast_mul,Nat.cast_sub h,Nat.cast_one]
  · simp [Nat.eq_zero_of_not_pos h]

theorem touching (x : R) (hx : x ∈ S) :
    ((S.offDiag.filter (fun e => e.1 = x ∨ e.2 = x)).card : ℝ) =
      2 * (S.card - 1 : ℝ) := by
  let A := ({x} : Finset R) ×ˢ (S.erase x)
  let B := (S.erase x) ×ˢ ({x} : Finset R)
  have he : S.offDiag.filter (fun e => e.1 = x ∨ e.2 = x) = A ∪ B := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_offDiag,A,B,mem_union,mem_product,mem_singleton,mem_erase]
    constructor
    · rintro ⟨⟨ha,hb,hne⟩,rfl | rfl⟩
      · exact .inl ⟨rfl,hne.symm,hb⟩
      · exact .inr ⟨⟨hne,ha⟩,rfl⟩
    · rintro (⟨rfl,hne,hb⟩ | ⟨⟨hne,ha⟩,rfl⟩)
      · exact ⟨⟨hx,hb,hne.symm⟩,.inl rfl⟩
      · exact ⟨⟨ha,hx,hne⟩,.inr rfl⟩
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro e ha hb
    exact (mem_erase.mp (mem_product.mp hb).1).1 (mem_singleton.mp (mem_product.mp ha).1)
  rw [he,card_union_of_disjoint hd]
  have hc : ((S.erase x).card : ℝ) = S.card - 1 := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨_,hx⟩),Nat.cast_one]
  simp only [A,B,card_product,card_singleton,one_mul,mul_one,Nat.cast_add,hc,two_mul]

variable [Fintype R] (N : J → Finset R) {α : ℝ}

structure Valid (N : J → Finset R) (α : ℝ) : Prop where
  positive : 0 < α
  enough : ∀ j, 2 ≤ (N j).card
  upper : ∀ j, α * (N j).card ≤ 1

variable {N}

omit [DecidableEq R] [Fintype R] in
theorem Valid.pos (h : Valid N α) (j) : 0 < ((N j).card : ℝ) - 1 := by
  have hh : (2 : ℝ) ≤ (N j).card := by exact_mod_cast h.enough j
  linarith

def Valid.diag (h : Valid N α) (j : J) : R × R :=
  let x := (card_pos.mp (show 0 < (N j).card by have := h.enough j; omega)).choose
  (x,x)

def Valid.distribution (h : Valid N α) : ProductLaw (fun _ : J => R × R) where
  mass j e := (if e ∈ (N j).offDiag then α / ((N j).card - 1 : ℝ) else 0) +
    if e = h.diag j then 1 - α * (N j).card else 0
  nonneg j e := by
    apply add_nonneg
    · split
      · exact (div_pos h.positive (h.pos _)).le
      · exact le_rfl
    · split
      · exact sub_nonneg.mpr (h.upper _)
      · exact le_rfl
  total j := by
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    have he : (univ.filter fun e => e ∈ (N j).offDiag) = (N j).offDiag := by ext; simp
    rw [he,pairs_card]
    simp only [sum_ite_eq',mem_univ,ite_true]
    have hh := h.pos j
    field_simp
    ring

theorem Valid.mass (h : Valid N α) {j e} (he : e ∈ (N j).offDiag) :
    h.distribution.mass j e = α / ((N j).card - 1 : ℝ) := by
  have hn : e ≠ h.diag j := by
    rintro rfl
    exact (mem_offDiag.mp he).2.2 rfl
  simp only [distribution,ite_eq_left he,ite_eq_right hn,add_zero]

variable (N) [Fintype J] [DecidableEq J]

def frame (J R : Type*) : Frame (J × R × R) R :=
  ⟨fun e => e.2.1,fun e => e.2.2⟩

def active : Finset (J × R × R) := univ.filter fun e => e.2 ∈ (N e.1).offDiag

omit [DecidableEq J] in
@[simp] theorem mem_active {e} : e ∈ active N ↔ e.2 ∈ (N e.1).offDiag := by simp [active]

variable {N}

theorem Valid.expectation (h : Valid N α) (E : Finset (J × R × R)) :
    expected h.distribution (active N ∩ E) =
      ∑ j, ((N j).offDiag.filter fun e => (j,e) ∈ E).card * (α / ((N j).card - 1 : ℝ)) := by
  have he : univ.filter (fun e => e ∈ active N ∩ E) = active N ∩ E := by ext; simp
  rw [expected,← he,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro j _
  rw [← nsmul_eq_mul,← sum_const]
  have he' : (N j).offDiag.filter (fun e => (j,e) ∈ E) =
      univ.filter (fun e => (j,e) ∈ active N ∩ E) := by ext; simp
  rw [he',sum_filter]
  refine sum_congr rfl ?_
  intro e _
  split
  · exact h.mass ((mem_active N).mp (mem_inter.mp ‹_›).1)
  · rfl

theorem Valid.incident_mean (h : Valid N α) (x : R) :
    expected h.distribution (active N ∩ (frame J R).incident x) =
      (univ.filter fun j => x ∈ N j).card * (2 * α) := by
  rw [h.expectation,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl ?_
  intro j _
  simp only [Frame.mem_incident,frame]
  split
  · rename_i hx
    rw [touching x hx]
    have hh := h.pos j
    field_simp
  · rename_i hx
    have hh : (N j).offDiag.filter (fun e => e.1 = x ∨ e.2 = x) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro e he
      obtain ⟨hs,ha | ha⟩ := mem_filter.mp he
      · exact hx (ha ▸ (mem_offDiag.mp hs).1)
      · exact hx (ha ▸ (mem_offDiag.mp hs).2.1)
    simp [hh]

theorem Valid.internal_mean (h : Valid N α) (X : Finset R) :
    expected h.distribution (active N ∩ (frame J R).inside X) =
      ∑ j, α * (N j ∩ X).card * (((N j ∩ X).card - 1 : ℝ) / ((N j).card - 1 : ℝ)) := by
  rw [h.expectation]
  refine sum_congr rfl ?_
  intro j _
  have he : (N j).offDiag.filter (fun e => (j,e) ∈ (frame J R).inside X) =
      (N j ∩ X).offDiag := by
    ext e
    simp only [mem_filter,mem_offDiag,Frame.mem_inside,frame,mem_inter]
    tauto
  rw [he,pairs_card]
  ring

end Chvatal.V49.Marks

end
end

/- Chvatal.V49.Marks.Heavy -/
section

/-!
# Internal expectations for the graph on the marks

The neighborhoods with many marks in X are few by sparsity.
On the other neighborhoods we may use the small conditional
probability of selecting a second mark in X.
-/

noncomputable section

namespace Chvatal.V49.Marks

open Finset Thinning Quant
open scoped Classical

variable {J R : Type*} [Fintype J] [DecidableEq R] {N : J → Finset R} {M : ℕ}

def rate : ℝ := 0.645 * k / f
def Δ : ℕ := 25625000
def density : ℝ := γ * f
def low : ℝ := βR * f
def high : ℝ := 0.05631 * f

theorem rate_pos : 0 < rate := by norm_num [rate,k,f]
theorem density_pos : 0 < density := by norm_num [density,γ,f]
theorem low_large : 2 ≤ low := by norm_num [low,βR,k,f]

structure Data (N : J → Finset R) (M : ℕ) : Prop where
  length : ∀ j, low ≤ ((N j).card : ℝ) ∧ ((N j).card : ℝ) ≤ 1.549 * f / k
  count : ∀ x, 0.05591 * f ≤ ((univ.filter fun j => x ∈ N j).card : ℝ) ∧
    ((univ.filter fun j => x ∈ N j).card : ℝ) ≤ high
  sparse : ∀ X : Finset R, X.card ≤ M → ∀ W : Finset J, W.card ≤ 100 * X.card →
    ∑ j ∈ W, ((N j ∩ X).card : ℝ) ≤ density * (X.card + (W.card : ℝ))

namespace Data

theorem valid (h : Data N M) : Valid N rate := by
  refine ⟨rate_pos,fun j => ?_,fun j => ?_⟩
  · have hh := low_large.trans (h.length j).1
    exact_mod_cast hh
  · exact (mul_le_mul_of_nonneg_left (h.length j).2 rate_pos.le).trans (by norm_num [rate,k,f])

theorem total (h : Data N M) (X : Finset R) :
    ∑ j, ((N j ∩ X).card : ℝ) ≤ high * X.card := by
  have he (j : J) : N j ∩ X = X.bipartiteAbove (fun j x => x ∈ N j) j := by
    ext x
    simp [bipartiteAbove,and_comm]
  simp_rw [he]
  rw [← Nat.cast_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    Nat.cast_sum,mul_comm]
  have he' (x : R) : univ.bipartiteBelow (fun j x => x ∈ N j) x =
      univ.filter (fun j => x ∈ N j) := by ext; simp [bipartiteBelow]
  simp_rw [he']
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul X (fun x => ((univ.filter fun j => x ∈ N j).card : ℝ)) high
      (fun x _ => (h.count x).2)

def heavy (N : J → Finset R) (X : Finset R) :=
  univ.filter fun j => 1.01 * density < ((N j ∩ X).card : ℝ)

theorem heavy_bound (h : Data N M) (X : Finset R) (hx : X.card ≤ M) :
    ∑ j ∈ heavy N X, ((N j ∩ X).card : ℝ) ≤ 101 * density * X.card := by
  have hc : (heavy N X).card ≤ 100 * X.card := by
    by_contra! hbad
    have hn : X.Nonempty := by
      by_contra hm
      rw [not_nonempty_iff_eq_empty.mp hm] at hbad
      have hh : ¬ 1.01 * density < 0 := by linarith [density_pos]
      simp [heavy,hh] at hbad
    obtain ⟨W,hw,hc⟩ := exists_subset_card_eq hbad.le
    have hn' : W.Nonempty := card_pos.mp (by rw [hc]; exact Nat.mul_pos (by decide) (card_pos.mpr hn))
    have hh := sum_lt_sum_of_nonempty hn' (fun j hj => (mem_filter.mp (hw hj)).2)
    rw [sum_const,nsmul_eq_mul] at hh
    have ht := h.sparse X hx W hc.le
    rw [hc] at hh ht
    push_cast at hh ht
    linarith only [hh,ht]
  refine (h.sparse X hx _ hc).trans ?_
  have hw : ((heavy N X).card : ℝ) ≤ 100 * X.card := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_left hw density_pos.le]

def contribution (N : J → Finset R) (X : Finset R) (j : J) : ℝ :=
  rate * (N j ∩ X).card * (((N j ∩ X).card - 1 : ℝ) / ((N j).card - 1 : ℝ))

theorem small (h : Data N M) (X : Finset R) (hx : X.card ≤ M) :
    ∑ j, contribution N X j ≤ 3.85 / 10^5 * X.card := by
  let c := 1.01 * density / low
  have hl' : 0 < low := by linarith [low_large]
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) density_pos.le) hl'.le
  have hr := rate_pos
  have hh (j) : contribution N X j ≤
      (if j ∈ heavy N X then rate * (N j ∩ X).card else 0) +
        rate * c * (N j ∩ X).card := by
    have hm : ((N j ∩ X).card : ℝ) ≤ (N j).card := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hd := h.valid.pos j
    unfold contribution
    split
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hd).mpr (by linarith))
    · rename_i hn
      have hd' := (h.length j).1
      have hh' : ((N j ∩ X).card : ℝ) ≤ 1.01 * density :=
        le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [zero_add,mul_right_comm rate c]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold c
      rw [div_le_div_iff₀ hd hl']
      have hs : 1.01 * density ≤ low := by norm_num [density,γ,low,βR,k,f]
      linarith only [hs,mul_le_mul_of_nonneg_left hd' (show 0 ≤ 1.01 * density by linarith [density_pos]),
        mul_le_mul_of_nonneg_right hh' hl'.le]
  refine (sum_le_sum (s := univ) (fun j _ => hh j)).trans ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum]
  rw [show (univ.filter fun j => j ∈ heavy N X) = heavy N X by ext; simp]
  have hnum : rate * (101 * density) + rate * c * high ≤ 3.85 / 10^5 := by
    norm_num [rate,c,low,density,high,γ,βR,k,f]
  have hb := mul_le_mul_of_nonneg_left (h.heavy_bound X hx) hr.le
  have ht := mul_le_mul_of_nonneg_left (h.total X) (mul_nonneg hr.le hc)
  linarith only [hb,ht,mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg (α := ℝ) X.card)]

theorem tiny (h : Data N M) (X : Finset R) (hx : X.card ≤ 500) :
    ∑ j, contribution N X j ≤ 7 / 10^12 * X.card := by
  let c := 499 / (low - 1)
  have hl : 0 < low - 1 := by linarith [low_large]
  have hc : 0 < c := by unfold c; positivity
  have hr := rate_pos
  have hh (j) : contribution N X j ≤ rate * c * (N j ∩ X).card := by
    have hm : ((N j ∩ X).card : ℝ) ≤ 500 := by
      exact_mod_cast (card_le_card inter_subset_right).trans hx
    unfold contribution
    rw [mul_right_comm rate c]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold c
    rw [div_le_div_iff₀ (h.valid.pos j) hl]
    linarith only [mul_le_mul_of_nonneg_right hm hl.le,(h.length j).1]
  refine (sum_le_sum (s := univ) (fun j _ => hh j)).trans ?_
  rw [← mul_sum]
  have hnum : rate * c * high ≤ 7 / 10^12 := by norm_num [rate,c,low,high,βR,k,f]
  exact (mul_le_mul_of_nonneg_left (h.total X) (mul_pos hr hc).le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _))

end Data
end Chvatal.V49.Marks

end
end

/- Chvatal.V49.Marks.Sample -/
section

/-!
# Simultaneously choosing all paths of length two

The expected degree of a mark is twice the common rate times
the number of connectors listing it. A corresponding degree
test uses only those connectors.
-/

noncomputable section

namespace Chvatal.V49.Marks

open Finset Thinning LocalLemma Quant
open scoped Classical

variable {J R : Type*} [Fintype J] [DecidableEq J] [DecidableEq R] [Fintype R]
    {N : J → Finset R} {M : ℕ}

namespace Data

theorem scope_subset (N : J → Finset R) (a : R) :
    scope (active N ∩ (frame J R).incident a) ⊆ univ.filter (fun j => a ∈ N j) := by
  intro j hj
  obtain ⟨e,he⟩ := mem_scope.mp hj
  obtain ⟨hs,hi⟩ := mem_inter.mp he
  obtain ⟨hl,hr,_⟩ := mem_offDiag.mp ((mem_active N).mp hs)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (frame J R).mem_incident.mp hi with h | h
  · exact h ▸ hl
  · exact h ▸ hr

theorem sizes (h : Data N M) (a : R) :
    (scope (active N ∩ (frame J R).incident a)).card ≤ 10^54 := by
  refine (card_le_card (scope_subset N a)).trans ?_
  have hh : ((univ.filter fun j => a ∈ N j).card : ℝ) ≤ 10^54 :=
    (h.count a).2.trans (by norm_num [high,f])
  exact_mod_cast hh

theorem occurrences (h : Data N M) (j : J) :
    (testsAt (fun a => scope (active N ∩ (frame J R).incident a)) j).card ≤ 10^54 := by
  have hh : ((N j).card : ℝ) ≤ 10^54 := (h.length j).2.trans (by norm_num [f,k])
  refine le_trans (card_le_card ?_) (show (N j).card ≤ 10^54 by exact_mod_cast hh)
  intro x hx
  exact (mem_filter.mp (scope_subset N x (mem_filter.mp hx).2)).2

theorem mean (h : Data N M) (a : R) :
    25243365 ≤ expected h.valid.distribution (active N ∩ (frame J R).incident a) ∧
    expected h.valid.distribution (active N ∩ (frame J R).incident a) ≤ 25423965 := by
  rw [h.valid.incident_mean]
  have hp := mul_pos (show (0 : ℝ) < 2 by norm_num) rate_pos
  exact ⟨le_trans (by norm_num [f,k,rate]) (mul_le_mul_of_nonneg_right (h.count a).1 hp.le),
    (mul_le_mul_of_nonneg_right (h.count a).2 hp.le).trans (by norm_num [f,k,rate,high])⟩

theorem sample (h : Data N M) :
    ∃ (H : Finset J) (x : J → R × R), (∀ j ∈ H, x j ∈ (N j).offDiag) ∧
      (∀ a, δ₀ ≤ (H.filter fun j => (x j).1 = a ∨ (x j).2 = a).card ∧
        (H.filter fun j => (x j).1 = a ∨ (x j).2 = a).card ≤ Δ) ∧
      ∀ X : Finset R, X.card ≤ M →
        (H.filter fun j => (x j).1 ∈ X ∧ (x j).2 ∈ X).card ≤ 3 * X.card := by
  have hn (e) (he : e ∈ active N) : (frame J R).left e ≠ (frame J R).right e :=
    (mem_offDiag.mp ((mem_active N).mp he)).2.2
  obtain ⟨x,_,hd,hs⟩ := Trials.trials h.valid.distribution (frame J R) (active N)
    (u := 2) (M := M) (d := Δ) (ε := 3.85 / 10^5)
    (by norm_num [Δ]) (by norm_num [Δ]) (by decide)
    (by norm_num) (by norm_num [Δ]) hn
    (fun a => (h.mean a).2.trans (by norm_num [Δ])) h.sizes h.occurrences
    (fun X hX => (h.valid.internal_mean X).trans_le (h.small X hX))
    (fun X _ ht => (h.valid.internal_mean X).trans_le (h.tiny X ht))
  let H := univ.filter fun j => x j ∈ (N j).offDiag
  have count (E : Finset (J × R × R)) :
      (draw x ∩ (active N ∩ E)).card = (H.filter fun j => (j,x j) ∈ E).card := by
    rw [count_draw]
    congr 1
    ext j
    simp only [H,mem_filter,mem_univ,true_and,mem_inter,mem_active]
  refine ⟨H,x,fun j hj => (mem_filter.mp hj).2,?_,?_⟩
  · intro a
    have hh := abs_le.mp (hd a)
    unfold Trials.hits at hh
    rw [count] at hh
    simp only [Frame.mem_incident,frame] at hh
    have hm := h.mean a
    simp only [frame] at hm
    norm_num [Δ] at hh
    let n := (H.filter fun j => (x j).1 = a ∨ (x j).2 = a).card
    have h₁ : (δ₀ : ℝ) ≤ n := by unfold n; rw [show (δ₀ : ℝ) = 25000000 by norm_num [δ₀]]; linarith
    have h₂ : (n : ℝ) ≤ Δ := by unfold n; rw [show (Δ : ℝ) = 25625000 by norm_num [Δ]]; linarith
    exact ⟨Nat.cast_le.mp h₁,Nat.cast_le.mp h₂⟩
  · intro X hX
    have hh := hs X hX
    rw [count] at hh
    simpa only [Frame.mem_inside,frame] using hh

end Data
end Chvatal.V49.Marks

end

/-!
# Translating the factor hypotheses to the lists of connectors

Each listed incidence between W and X maps to an edge in the
induced graph on their union. The two sides are disjoint, so
the map from incidences to unordered edges is injective.
-/

noncomputable section

namespace Chvatal.V49.Marks

open Finset SimpleGraph Quant
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {M : ℕ}

def lists (F : SimpleGraph V) (R Z : Set V) (j : Z) :=
  (Chvatal.Cells.nbr F R j.val).toFinite.toFinset

@[simp] theorem mem_lists {j : Z} {x : R} : x ∈ lists F R Z j ↔ F.Adj j.val x.val := by
  simp [lists,Chvatal.Cells.nbr]

theorem length (j : Z) : (lists F R Z j).card = (R ∩ F.neighborSet j.val).ncard := by
  rw [lists,← Set.ncard_eq_toFinset_card,Chvatal.Cells.nbr_card]

theorem frequency (x : R) :
    (univ.filter fun j => x ∈ lists F R Z j).card = (Z ∩ F.neighborSet x.val).ncard := by
  rw [← Set.ncard_coe_finset,← Chvatal.Cells.nbr_card]
  congr 1
  ext j
  simp [Chvatal.Cells.nbr,adj_comm]

theorem sparse_count (hd : Disjoint R Z)
    (hs : ∀ Y : Set V, Y.ncard ≤ 101 * M →
      ((F.induce Y).edgeSet.ncard : ℝ) ≤ γ * f * Y.ncard)
    (X : Finset R) (hx : X.card ≤ M) (W : Finset Z) (hw : W.card ≤ 100 * X.card) :
    ∑ j ∈ W, ((lists F R Z j ∩ X).card : ℝ) ≤ density * (X.card + (W.card : ℝ)) := by
  let A := Subtype.val '' (↑X : Set R)
  let B := Subtype.val '' (↑W : Set Z)
  let Y := A ∪ B
  have hc : Y.ncard ≤ X.card + W.card := by
    refine (Set.ncard_union_le _ _).trans ?_
    unfold A B
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_image_of_injective _
      Subtype.val_injective,Set.ncard_coe_finset,Set.ncard_coe_finset]
  let T := Sym2.map (Subtype.val : Y → V) '' (F.induce Y).edgeSet
  let S := W.sigma fun j => lists F R Z j ∩ X
  let p := fun e : Σ _ : Z, R => s(e.1.val,e.2.val)
  have he : S.card ≤ T.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn p ?_ ?_
    · intro e he
      obtain ⟨hj,hx⟩ := mem_sigma.mp he
      obtain ⟨ha,hx⟩ := mem_inter.mp hx
      let z : Y := ⟨e.1.val,.inr ⟨e.1,hj,rfl⟩⟩
      let x : Y := ⟨e.2.val,.inl ⟨e.2,hx,rfl⟩⟩
      exact ⟨s(z,x),mem_lists.mp ha,rfl⟩
    · rintro ⟨j,x⟩ _ ⟨k,y⟩ _ h
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
      · have hj : j = k := Subtype.ext h₁
        have hx : x = y := Subtype.ext h₂
        rw [hj,hx]
      · exact (hd.symm.ne_of_mem j.property y.property h₁).elim
  have hcard := he.trans (show T.ncard ≤ (F.induce Y).edgeSet.ncard from Set.ncard_image_le)
  rw [← Nat.cast_sum,← card_sigma]
  refine (Nat.cast_le.mpr hcard).trans ((hs Y (by omega)).trans ?_)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) density_pos.le

theorem data (hd : Disjoint R Z)
    (hz : ∀ z ∈ Z, βR * f ≤ ((R ∩ F.neighborSet z).ncard : ℝ) ∧
      ((R ∩ F.neighborSet z).ncard : ℝ) ≤ 1.549 * f / k)
    (hr : ∀ x ∈ R, 0.05591 * f ≤ ((Z ∩ F.neighborSet x).ncard : ℝ) ∧
      ((Z ∩ F.neighborSet x).ncard : ℝ) ≤ 0.05631 * f)
    (hs : ∀ Y : Set V, Y.ncard ≤ 101 * M →
      ((F.induce Y).edgeSet.ncard : ℝ) ≤ γ * f * Y.ncard) : Data (lists F R Z) M := by
  refine ⟨?_,?_,sparse_count hd hs⟩
  · intro j
    rw [length]
    exact hz _ j.property
  · intro x
    rw [frequency]
    exact hr _ x.property

end Chvatal.V49.Marks

end
end

/- Chvatal.V49.Marks -/
section

/-!
# Paths of length two between marks

The edge set of the loopless multigraph is a subset of the
connectors. Thus a connector represents at most one edge, and
different edges may have the same endpoints. The ordered choice
of endpoints designates the first endpoint as the owner.
-/

noncomputable section

namespace Chvatal.V49.Marks

open Finset SimpleGraph Quant
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {R Z : Set V} {s : ℕ}

structure Paths (F : SimpleGraph V) (R Z : Set V) where
  used : Finset Z
  left : used → R
  right : used → R
  first : ∀ e, F.Adj (left e).val e.val.val
  second : ∀ e, F.Adj e.val.val (right e).val
  distinct : ∀ e, left e ≠ right e

namespace Paths

variable (L : Paths F R Z)

def incident (x : R) := univ.filter fun e => L.left e = x ∨ L.right e = x

def internal (X : Finset R) := univ.filter fun e => L.left e ∈ X ∧ L.right e ∈ X

def owned (x : R) := univ.filter fun e => L.left e = x

structure Bounds (s : ℕ) : Prop where
  degree : ∀ x, δ₀ ≤ (L.incident x).card ∧ (L.incident x).card ≤ Δ
  sparse : ∀ X : Finset R, X.card ≤ s ^ 10 → (L.internal X).card ≤ 3 * X.card

theorem Bounds.ownership {L : Paths F R Z} (h : L.Bounds s) (x : R) : (L.owned x).card ≤ Δ :=
  (card_le_card (show L.owned x ⊆ L.incident x from fun _ he =>
    mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp he).2⟩)).trans (h.degree x).2

end Paths

theorem count_used {J : Type*} (H : Finset J) (p : J → Prop) [DecidablePred p] :
    (univ.filter fun e : H => p e.val).card = (H.filter p).card := by
  rw [univ_eq_attach,filter_attach,card_map,card_attach]

variable [Fintype V]

theorem paths_of_data (h : Data (lists F R Z) (s ^ 10)) :
    ∃ L : Paths F R Z, L.Bounds s := by
  obtain ⟨H,x,hx,hd,hs⟩ := h.sample
  let L : Paths F R Z := {
    used := H
    left := fun e => (x e.val).1
    right := fun e => (x e.val).2
    first := fun e => (mem_lists.mp (mem_offDiag.mp (hx _ e.property)).1).symm
    second := fun e => mem_lists.mp (mem_offDiag.mp (hx _ e.property)).2.1
    distinct := fun e => (mem_offDiag.mp (hx _ e.property)).2.2 }
  refine ⟨L,?_,?_⟩
  · intro a
    have hh : (L.incident a).card = (H.filter fun j => (x j).1 = a ∨ (x j).2 = a).card :=
      count_used H (fun j => (x j).1 = a ∨ (x j).2 = a)
    rw [hh]
    exact hd a
  · intro X hX
    have hh : (L.internal X).card = (H.filter fun j => (x j).1 ∈ X ∧ (x j).2 ∈ X).card :=
      count_used H (fun j => (x j).1 ∈ X ∧ (x j).2 ∈ X)
    rw [hh]
    exact hs X hX

/-- The factor and sparsity hypotheses of Section 8.2 suffice.
The upper degree bound Δ is exactly 1.025 times the lower bound. -/
theorem links (hs : 2 ≤ s) (hd : Disjoint R Z)
    (hz : ∀ z ∈ Z, βR * f ≤ ((R ∩ F.neighborSet z).ncard : ℝ) ∧
      ((R ∩ F.neighborSet z).ncard : ℝ) ≤ 1.549 * f / k)
    (hr : ∀ x ∈ R, 0.05591 * f ≤ ((Z ∩ F.neighborSet x).ncard : ℝ) ∧
      ((Z ∩ F.neighborSet x).ncard : ℝ) ≤ 0.05631 * f)
    (hsmall : ∀ Y : Set V, Y.ncard ≤ s ^ 100 →
      ((F.induce Y).edgeSet.ncard : ℝ) ≤ γ * f * Y.ncard) :
    ∃ L : Paths F R Z, L.Bounds s := by
  have hh : 101 * s ^ 10 ≤ s ^ 100 := by
    rw [show 100 = 90 + 10 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num : 101 ≤ (2 : ℕ) ^ 90) (Nat.pow_le_pow_left hs _))
  exact paths_of_data (data hd hz hr (fun Y hY => hsmall _ (hY.trans hh)))

end Chvatal.V49.Marks

end
end

/- Chvatal.V49.Cells.Growth -/
section

/-!
# Growth of balls in the multigraph on the marks

The degree sum over a ball counts its internal edges twice. After
subtracting that internal count, every edge counted lies in the
next ball. Sparsity bounds both internal counts.
-/

noncomputable section

namespace Chvatal.V49.Marks.Paths

open Finset SimpleGraph Quant
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {R Z : Set V} {s : ℕ} (L : Paths G R Z)

def star (x : R) : Finset R :=
  insert x ((L.incident x).image fun j => if L.left j = x then L.right j else L.left j)

theorem mem_star {x y : R} :
    y ∈ L.star x ↔ y = x ∨ ∃ j, (L.left j = x ∧ L.right j = y) ∨ (L.right j = x ∧ L.left j = y) := by
  rw [star, mem_insert, mem_image]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j, hj, hj'⟩
    refine ⟨j, ?_⟩
    split at hj'
    · exact Or.inl ⟨by assumption, hj'⟩
    · exact Or.inr ⟨(mem_filter.mp hj).2.resolve_left (by assumption), hj'⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hj.imp And.left And.left⟩
    · split
      · rcases hj with h | h
        · exact h.2
        · exact (L.distinct j (h.1.trans (by symm; assumption)).symm).elim
      · rename_i hn
        exact (hj.resolve_left (fun h => hn h.1)).2

theorem star_symm {x y : R} (h : y ∈ L.star x) : x ∈ L.star y := by
  rw [mem_star] at h ⊢
  rcases h with rfl | ⟨j, h | h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, Or.inr h.symm⟩
  · exact Or.inr ⟨j, Or.inl h.symm⟩

def ball (x : R) : ℕ → Finset R
  | 0 => {x}
  | n + 1 => (ball x n).biUnion L.star

theorem mem_ball {x y : R} {n : ℕ} :
    y ∈ L.ball x (n + 1) ↔ ∃ z ∈ L.ball x n, y ∈ L.star z := by
  rw [ball, mem_biUnion]

theorem ball_step {x y : R} {n : ℕ} (h : y ∈ L.ball x n) : y ∈ L.ball x (n + 1) :=
  L.mem_ball.mpr ⟨y, h, L.mem_star.mpr (Or.inl rfl)⟩

theorem ball_mono (x : R) {i j : ℕ} (h : i ≤ j) : L.ball x i ⊆ L.ball x j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ _ _ ih => exact fun _ hy => L.ball_step (ih hy)

theorem ball_self (x : R) (n : ℕ) : x ∈ L.ball x n :=
  L.ball_mono x (Nat.zero_le n) (by simp [ball])

theorem triangle {x y z : R} {m n : ℕ}
    (h : y ∈ L.ball x m) (h' : z ∈ L.ball y n) : z ∈ L.ball x (m + n) := by
  induction n generalizing z with
  | zero =>
    have : z = y := by simpa [ball] using h'
    exact this.symm ▸ h
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := L.mem_ball.mp h'
    exact L.mem_ball.mpr ⟨w, ih hw, hw'⟩

theorem symm {x y : R} {n : ℕ} (h : y ∈ L.ball x n) : x ∈ L.ball y n := by
  induction n generalizing y with
  | zero => simpa [ball, eq_comm] using h
  | succ n ih =>
    obtain ⟨z, hz, hz'⟩ := L.mem_ball.mp h
    have hz₁ : z ∈ L.ball y 1 :=
      L.mem_ball.mpr ⟨y, L.ball_self y 0, L.star_symm hz'⟩
    rw [add_comm]
    exact L.triangle hz₁ (ih hz)

theorem ball_upper (hdeg : ∀ v, (L.incident v).card ≤ Δ) (x : R) (n : ℕ) :
    (L.ball x n).card ≤ (Δ + 1) ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ]
    refine card_biUnion_le.trans ?_
    have hstar (y : R) : (L.star y).card ≤ Δ + 1 := by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        (card_image_le.trans (hdeg y)) 1)
    refine (sum_le_card_nsmul _ _ _ (fun y _ => hstar y)).trans ?_
    exact Nat.mul_le_mul_right _ ih

theorem expansion (h : L.Bounds s) (x : R) (n : ℕ)
    (hn : (L.ball x (n + 1)).card ≤ s ^ 10) :
    24999997 * (L.ball x n).card ≤ 3 * (L.ball x (n + 1)).card := by
  let X := L.ball x n
  let Y := L.ball x (n+1)
  let A := univ.filter fun e => L.left e ∈ X
  let B := univ.filter fun e => L.right e ∈ X
  have h₁ : A ∩ B = L.internal X := by ext; simp [A,B,internal]
  have h₂ : A ∪ B ⊆ L.internal Y := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp he with he | he
    · have hl := (mem_filter.mp he).2
      exact ⟨L.ball_step hl,L.mem_ball.mpr ⟨_,hl,L.mem_star.mpr (.inr ⟨e,.inl ⟨rfl,rfl⟩⟩)⟩⟩
    · have hr := (mem_filter.mp he).2
      exact ⟨L.mem_ball.mpr ⟨_,hr,L.mem_star.mpr (.inr ⟨e,.inr ⟨rfl,rfl⟩⟩)⟩,L.ball_step hr⟩
  have hh : δ₀ * X.card ≤ A.card + B.card := by
    unfold A B
    rw [← sum_card_fiberwise_eq_card_filter univ X L.left,
      ← sum_card_fiberwise_eq_card_filter univ X L.right,← sum_add_distrib,
      Nat.mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a _
    refine (h.degree a).1.trans ?_
    have he : L.incident a = (univ.filter fun e => L.left e = a) ∪
        (univ.filter fun e => L.right e = a) := by ext; simp [incident]
    rw [he]
    exact card_union_le _ _
  have hx := h.sparse X ((card_le_card (L.ball_mono x (Nat.le_succ n))).trans hn)
  have hy := (card_le_card h₂).trans (h.sparse Y hn)
  have hu := card_union_add_card_inter A B
  rw [h₁] at hu
  unfold δ₀ at hh
  change 24999997 * X.card ≤ 3 * Y.card
  omega

set_option exponentiation.threshold 2100 in
theorem upper_constant : (Δ : ℝ) + 1 ≤ (δ₀ : ℝ) ^ (1.0015 : ℝ) := by
  have hp : (0 : ℝ) < δ₀ := by norm_num [δ₀]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2000 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hp.le,
    show (1.0015 : ℝ) * (2000 : ℕ) = (2003 : ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast (show (Δ + 1) ^ 2000 ≤ δ₀ ^ 2003 by decide)

set_option exponentiation.threshold 2100 in
theorem lower_constant : (δ₀ : ℝ) ^ (0.9355 : ℝ) ≤ 24999997 / 3 := by
  have hp : (0 : ℝ) < δ₀ := by norm_num [δ₀]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2000 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hp.le,
    show (0.9355 : ℝ) * (2000 : ℕ) = (1871 : ℕ) by norm_num,Real.rpow_natCast,
    div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast (show δ₀ ^ 1871 * 3 ^ 2000 ≤ 24999997 ^ 2000 by decide)

theorem ball_lower (h : L.Bounds s) (x : R) (n : ℕ) (hn : (L.ball x n).card ≤ s ^ 10) :
    ((δ₀ : ℝ) ^ (0.9355 : ℝ)) ^ n ≤ ((L.ball x n).card : ℝ) := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [pow_succ]
    have hh := ih ((card_le_card (L.ball_mono x (Nat.le_succ n))).trans hn)
    refine (mul_le_mul hh lower_constant (by positivity) (by positivity)).trans ?_
    have hc : 24999997 * ((L.ball x n).card : ℝ) ≤ 3 * (L.ball x (n + 1)).card := by
      exact_mod_cast L.expansion h x n hn
    linarith

theorem growth (h : L.Bounds s) (x : R) (n : ℕ) {ell : ℝ} (hell : (δ₀ : ℝ) ^ ell = s)
    (hn : (n : ℝ) ≤ 2.3 * ell) :
    (δ₀ : ℝ) ^ (0.9355 * n : ℝ) ≤ ((L.ball x n).card : ℝ) ∧
      ((L.ball x n).card : ℝ) ≤ (δ₀ : ℝ) ^ (1.0015 * n : ℝ) := by
  have hd : (1 : ℝ) ≤ δ₀ := by norm_num [δ₀]
  have hp := Nat.cast_nonneg (α := ℝ) δ₀
  have hhi : ((L.ball x n).card : ℝ) ≤ (δ₀ : ℝ) ^ (1.0015 * n : ℝ) := by
    rw [Real.rpow_mul_natCast hp]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) upper_constant n)
    exact_mod_cast L.ball_upper (fun v => (h.degree v).2) x n
  have hsize : (L.ball x n).card ≤ s ^ 10 := by
    have hh := hhi.trans (Real.rpow_le_rpow_of_exponent_le hd
      (show 1.0015 * (n : ℝ) ≤ ell * (10 : ℕ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [Real.rpow_mul_natCast hp,hell] at hh
    exact_mod_cast hh
  rw [Real.rpow_mul_natCast hp]
  exact ⟨L.ball_lower h x n hsize,hhi⟩

end Chvatal.V49.Marks.Paths

end
end

/- Chvatal.V49.Cells.Scales -/
section

/-!
# Restricting the tests for coverage

For a large ball it suffices to hit a fixed smaller subset.
The incidence at a marked vertex is still bounded by the
size of the full ball. The cost of the empty-set event uses
only the restricted test.
-/

noncomputable section

namespace Chvatal.V49.Marks

open LocalLemma Finset Chvatal.Cells
open scoped Classical

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] {p x : ℝ}

private theorem true_of_le {x y : Bool} (h : x ≤ y) (hx : x = true) : y = true := by
  subst x
  cases y
  · contradiction
  · rfl

theorem centers_capped (Q E T : J → Finset J) (w : I → J → ℝ)
    {t m a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 4 * p ^ 2 ≤ 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hm : 0 < m)
    (hs : ∀ i j, i ∈ Q j → j ∈ Q i) (hs' : ∀ i j, i ∈ E j → j ∈ E i)
    (hT : ∀ i, T i ⊆ E i)
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ m)
    (hb : b ≤ 1 / 8) (ha : ∀ j, 2 * (Q j).card * (4 * p ^ 2) +
      ((univ.filter fun i => w i j ≠ 0).card : ℝ) * x ≤ a)
    (hb' : ∀ j, (E j).card * x ≤ b) (hpay : ∀ j, (T j).card * (a + b) ≤ 1 / 4)
    (hpay' : ∀ i, (support (w i)).card * b ≤ 1 / 4)
    (he : ∀ j, Real.exp (-p * (T j).card) ≤ x / 2)
    (he' : ∀ i, Real.exp (((Real.exp 1 - 1) * (p * ∑ j, w i j) - t) / m) ≤ x / 2) :
    ∃ C : Finset J, (∀ i ∈ C, ∀ j ∈ C, j ∈ Q i → i = j) ∧
      (∀ j, ∃ i ∈ E j, i ∈ C) ∧ ∀ i, ∑ j ∈ C, w i j < t := by
  let F := (closeTests Q p hc).join (weightTests w t x hx hx')
  let G := emptyTests T x hx hx'
  let D := coin J p hp hp'
  have hinc (i) : Increasing (F.bad i) := by
    rcases i with e | i
    · intro u v huv hu j hj
      exact true_of_le (huv j) (hu j hj)
    · intro u v huv hu
      exact le_trans hu (selected_mono (hw i) huv)
  have hcF (j) : F.charge j ≤ a := by
    unfold F
    rw [Tests.charge_join, weight_charge]
    exact (add_le_add (close_charge Q hs hc _) le_rfl).trans (ha _)
  have hcG (j) : G.charge j ≤ b := by
    have hh : testsAt G.scope j ⊆ E j := fun i hi => hs' j i (hT i (mem_filter.mp hi).2)
    change (∑ _ ∈ testsAt G.scope j, x) ≤ b
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hh)) hx).trans (hb' _)
  have hf : F.Valid D b := Tests.valid_join _ _ _ (close_valid Q hp hp' hc hb)
    (weight_valid w t hp hp' hx hx' hm hw hw' hpay' he')
  obtain ⟨u, hu, hu'⟩ := Tests.mixed F G D hinc hcF hcG hf
    (empty_valid T hp hp' hx hx' hpay he)
  let C := univ.filter fun j => u j = true
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    by_contra hne
    apply hu (.inl ⟨(i, j), hij, hne⟩)
    intro k hk
    have hh : k = i ∨ k = j := by simpa using hk
    rcases hh with rfl | rfl
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp hj).2
  · intro j
    by_contra! h
    apply hu' j
    intro i hi
    have hh : ¬u i = true := fun he => h i (hT j hi) (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact Bool.eq_false_iff.mpr hh
  · intro i
    unfold C
    rw [sum_filter]
    exact lt_of_not_ge (hu (.inr i))

end Chvatal.V49.Marks

end

noncomputable section

/-!
# Numerical bounds for the choice of centers

The test for coverage of a large ball uses only a prescribed
subset of size ⌈s^2.1435⌉. We can therefore forbid all nearby
pairs of centers directly using the mixed local lemma.
-/

namespace Chvatal.V49.Marks

open Finset Chvatal.Cells
open scoped Classical

variable {s : ℝ}

theorem exp_small (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ)) :
    Real.exp (-(s ^ (0.0005 : ℝ))) ≤ s ^ (-100 : ℝ) / 2 := by
  have hp := zero_lt_one.trans_le hs
  have hn := Real.rpow_nonneg hp.le (0.0002 : ℝ)
  have he : s ^ (0.0002 : ℝ) ≤ Real.exp (s ^ (0.0002 : ℝ)) := by
    linarith [Real.add_one_le_exp (s ^ (0.0002 : ℝ))]
  have hh := Real.rpow_le_rpow hn he (show (0 : ℝ) ≤ 505000 by norm_num)
  rw [← Real.rpow_mul hp.le, ← Real.exp_mul, show (0.0002 : ℝ) * 505000 = 101 by norm_num] at hh
  have hx : s ^ (101 : ℝ) ≤ Real.exp (s ^ (0.0005 : ℝ)) :=
    hh.trans (Real.exp_le_exp.mpr (by
      linarith [gap hs h (show (0.0002 : ℝ) + 0.0001 ≤ 0.0005 by norm_num)]))
  rw [Real.exp_neg, Real.rpow_neg hp.le, div_eq_mul_inv, ← mul_inv]
  refine (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr ?_
  refine le_trans ?_ hx
  linarith [gap hs h (show (100 : ℝ) + 0.0001 ≤ 101 by norm_num),
    Real.rpow_nonneg hp.le (100 : ℝ)]

private theorem weighted_small (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    {z : ℝ} (hz : z ≤ s ^ (4.1177 : ℝ)) :
    Real.exp (((Real.exp 1 - 1) * (s ^ (-2.143 : ℝ) * z) - s ^ (1.9751 : ℝ)) /
      s ^ (1.9741 : ℝ)) ≤ s ^ (-100 : ℝ) / 2 := by
  have hp := zero_lt_one.trans_le hs
  have h0 := Real.rpow_nonneg hp.le (-2.143 : ℝ)
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have he₁ : Real.exp 1 ≤ 4 := by
    have hh : Real.exp (1 / 2) ≤ 2 := by
      have he₀ := Real.add_one_le_exp (-(1 / 2))
      rw [Real.exp_neg] at he₀
      refine le_of_mul_le_mul_right ?_ (show 0 < (Real.exp (1 / 2))⁻¹ by positivity)
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne']
      linarith
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  have hw : (Real.exp 1 - 1) * (s ^ (-2.143 : ℝ) * z) ≤ 3 * s ^ (1.9747 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz h0) he).trans ?_
    rw [← Real.rpow_add hp, show (-2.143 : ℝ) + 4.1177 = 1.9747 by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_small hs h)
  rw [div_le_iff₀ (by positivity), neg_mul, ← Real.rpow_add hp]
  linarith [gap hs h (show (1.9747 : ℝ) + 0.0001 ≤ 1.9751 by norm_num),
    gap hs h (show (0.0005 : ℝ) + 1.9741 + 0.0001 ≤ 1.9751 by norm_num),
    Real.rpow_nonneg hp.le (1.9751 : ℝ)]

private theorem charge_small (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    {u v : ℝ} (hu : u ≤ s ^ (2.1418 : ℝ)) (hv : v ≤ s ^ (5 : ℝ)) :
    2 * u * (4 * (s ^ (-2.143 : ℝ)) ^ 2) + v * s ^ (-100 : ℝ) ≤ s ^ (-2.144 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)) (by positivity))
    (mul_le_mul_of_nonneg_right hv (by positivity))) ?_
  rw [mul_mul_mul_comm, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
  push_cast
  rw [show (2.1418 : ℝ) + -2.143 * 2 = -2.1442 by norm_num,
    show (5 : ℝ) + -100 = -95 by norm_num]
  have h₁ := gap hs h (show (-2.1442 : ℝ) + 0.0001 ≤ -2.144 by norm_num)
  have h₂ := gap hs h (show (-95 : ℝ) + 0.0001 ≤ -2.144 by norm_num)
  linarith [Real.rpow_nonneg hp.le (-2.144 : ℝ)]

private theorem tiny (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    {u : ℝ} (hu : u + 0.0001 ≤ 0) : s ^ u ≤ 1 / 8 := by
  have hh := gap hs h hu
  rw [Real.rpow_zero] at hh
  linarith

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

/-- Selection at the numerical scales of Section 8.3. Weights here are
the sums over the shallow neighborhoods of the potential centers. -/
theorem centers_scaled (Q E : J → Finset J) (w : I → J → ℝ)
    (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    (hsym : ∀ i j, i ∈ Q j → j ∈ Q i) (hsym' : ∀ i j, i ∈ E j → j ∈ E i)
    (hq : ∀ j, ((Q j).card : ℝ) ≤ s ^ (2.1418 : ℝ))
    (he : ∀ j, s ^ (2.1435 : ℝ) ≤ ((E j).card : ℝ))
    (he' : ∀ j, ((E j).card : ℝ) ≤ s ^ (2.3 : ℝ))
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ s ^ (1.9741 : ℝ))
    (hw₁ : ∀ i, ∑ j, w i j ≤ s ^ (4.1177 : ℝ))
    (hw₂ : ∀ i, ((support (w i)).card : ℝ) ≤ s ^ (5 : ℝ))
    (hw₃ : ∀ j, ((univ.filter fun i => w i j ≠ 0).card : ℝ) ≤ s ^ (5 : ℝ)) :
    ∃ C : Finset J, (∀ i ∈ C, ∀ j ∈ C, j ∈ Q i → i = j) ∧
      (∀ j, ∃ i ∈ E j, i ∈ C) ∧ ∀ i, ∑ j ∈ C, w i j < s ^ (1.9751 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  have h₁ := tiny hs h (show (-2.143 : ℝ) + 0.0001 ≤ 0 by norm_num)
  have h₂ := tiny hs h (show (-100 : ℝ) + 0.0001 ≤ 0 by norm_num)
  have h₃ := tiny hs h (show (-40 : ℝ) + 0.0001 ≤ 0 by norm_num)
  have hx (j) : ⌈s ^ (2.1435 : ℝ)⌉₊ ≤ (E j).card := Nat.ceil_le.mpr (he j)
  choose T hT hcard using fun j => exists_subset_card_eq (hx j)
  have hlo (j) : s ^ (2.1435 : ℝ) ≤ ((T j).card : ℝ) := by
    rw [hcard]; exact Nat.le_ceil _
  have hhi (j) : ((T j).card : ℝ) ≤ s ^ (2.1436 : ℝ) := by
    rw [hcard]
    have hh := Nat.ceil_lt_add_one (show 0 ≤ s ^ (2.1435 : ℝ) by positivity)
    linarith [gap hs h (show (2.1435 : ℝ) + 0.0001 ≤ 2.1436 by norm_num),
      Real.one_le_rpow hs (show (0 : ℝ) ≤ 2.1435 by norm_num)]
  refine centers_capped Q E T w (p := s ^ (-2.143 : ℝ)) (x := s ^ (-100 : ℝ))
    (a := s ^ (-2.144 : ℝ)) (b := s ^ (-40 : ℝ)) (m := s ^ (1.9741 : ℝ))
    (by positivity) (by linarith) ?_ (by positivity) (by linarith) (by positivity)
    hsym hsym' hT hw hw' h₃ (fun j => charge_small hs h (hq j) (hw₃ j))
    ?_ ?_ ?_ ?_ (fun i => weighted_small hs h (hw₁ i))
  · nlinarith [Real.rpow_nonneg hp.le (-2.143 : ℝ)]
  · intro j
    refine (mul_le_mul_of_nonneg_right (he' j) (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  · intro j
    refine (mul_le_mul_of_nonneg_right (hhi j) (by positivity)).trans ?_
    rw [mul_add, ← Real.rpow_add hp, ← Real.rpow_add hp]
    linarith [tiny hs h (show (2.1436 : ℝ) + -2.144 + 0.0001 ≤ 0 by norm_num),
      tiny hs h (show (2.1436 : ℝ) + -40 + 0.0001 ≤ 0 by norm_num)]
  · intro i
    refine (mul_le_mul_of_nonneg_right (hw₂ i) (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    linarith [tiny hs h (show (5 : ℝ) + -40 + 0.0001 ≤ 0 by norm_num)]
  · intro j
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_small hs h)
    rw [neg_mul, neg_le_neg_iff]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlo j) (by positivity))
    rw [← Real.rpow_add hp, show (-2.143 : ℝ) + 2.1435 = 0.0005 by norm_num]

end Chvatal.V49.Marks

end
end

/- Chvatal.V49.Cells.Centers -/
section

/-!
# Weights of the shallow marks and their connectors

The block of a mark consists of the mark itself and the
connectors whose first endpoint it is. Different blocks are
disjoint. We use this when counting the influence of a mark
on the weight and when summing over the test sets.
-/

noncomputable section

namespace Chvatal.V49.Marks.Paths

open Finset SimpleGraph Chvatal.Cells
open scoped Classical

variable {V I : Type*} [Fintype I] {G : SimpleGraph V} {R Z : Set V} (L : Paths G R Z)

def block (v : R) : Finset V :=
  insert v.val ((L.owned v).image fun e => e.val.val)

theorem block_card {s : ℕ} (h : L.Bounds s) (v : R) : (L.block v).card ≤ Δ + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (h.ownership v)) 1)

theorem block_unique (hd : Disjoint R Z) {x y : R} {v : V}
    (hx : v ∈ L.block x) (hy : v ∈ L.block y) : x = y := by
  rcases mem_insert.mp hx with rfl | hx
  · rcases mem_insert.mp hy with h | hy
    · exact Subtype.ext h
    · obtain ⟨i,_,hi⟩ := mem_image.mp hy
      exact (hd.ne_of_mem x.2 i.val.2 hi.symm).elim
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hy with h | hy
    · exact (hd.ne_of_mem y.2 i.val.2 h.symm).elim
    · obtain ⟨j,hj,hij⟩ := mem_image.mp hy
      have hh : j = i := Subtype.ext (Subtype.ext hij)
      rw [hh] at hj
      exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

def covered (r : ℕ) (x : R) : Finset V := (L.ball x r).biUnion L.block

def shallow (r : ℕ) (C : Finset R) : Finset R := C.biUnion fun x => L.ball x r

def markWeight (B : Finset V) (x : R) : ℝ := ((L.block x ∩ B).card : ℝ)

def centerWeight (r : ℕ) (B : Finset V) (x : R) : ℝ := ((L.covered r x ∩ B).card : ℝ)

theorem weight_sum (hd : Disjoint R Z) (B : Finset V) (X : Finset R) :
    ∑ y ∈ X, L.markWeight B y = (((X.biUnion L.block) ∩ B).card : ℝ) := by
  let T (y : R) := L.block y ∩ B
  have he : X.biUnion T = X.biUnion L.block ∩ B := by
    ext v
    simp only [T, mem_biUnion, mem_inter, ← and_assoc, exists_and_right]
  have hh : (↑X : Set R).PairwiseDisjoint T := by
    intro x _ y _ hxy
    exact disjoint_left.mpr fun _ hv hv' =>
      hxy (L.block_unique hd (mem_inter.mp hv).1 (mem_inter.mp hv').1)
  rw [← he, card_biUnion hh, Nat.cast_sum]
  rfl

theorem weight_bound (hd : Disjoint R Z) (B : Finset V) (r : ℕ) (C : Finset R) :
    ∑ y ∈ L.shallow r C, L.markWeight B y ≤ ∑ x ∈ C, L.centerWeight r B x := by
  let T (x : R) := L.covered r x ∩ B
  have he : C.biUnion T = (L.shallow r C).biUnion L.block ∩ B := by
    ext v
    simp only [T, covered, shallow, biUnion_biUnion, mem_biUnion, mem_inter,
      ← and_assoc, exists_and_right]
  rw [L.weight_sum hd, ← he]
  refine (Nat.cast_le.mpr card_biUnion_le).trans_eq ?_
  rw [Nat.cast_sum]
  rfl

theorem covered_card {s : ℕ} (h : L.Bounds s) {r : ℕ} {u : ℝ} (hb : ∀ x, ((L.ball x r).card : ℝ) ≤ u)
    (x : R) : ((L.covered r x).card : ℝ) ≤ u * ((Δ : ℝ) + 1) := by
  have h : (L.covered r x).card ≤ (L.ball x r).card * (Δ + 1) :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun y _ => L.block_card h y))
  exact le_trans (by exact_mod_cast h :
    ((L.covered r x).card : ℝ) ≤ (L.ball x r).card * ((Δ : ℝ) + 1))
    (mul_le_mul_of_nonneg_right (hb x) (by positivity))

theorem covered_multiplicity [Fintype V] (hd : Disjoint R Z) {r : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hb : ∀ x, ((L.ball x r).card : ℝ) ≤ u) (v : V) :
    ((univ.filter fun x => v ∈ L.covered r x).card : ℝ) ≤ u := by
  by_cases hv : ∃ y, v ∈ L.block y
  · obtain ⟨y, hy⟩ := hv
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb y)
    intro x hx
    obtain ⟨z, hz, hz'⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    rw [L.block_unique hd hy hz']
    exact L.symm hz
  · have he : (univ.filter fun x => v ∈ L.covered r x) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro x hx
      obtain ⟨z, _, hz⟩ := mem_biUnion.mp (mem_filter.mp hx).2
      exact hv ⟨z, hz⟩
    simpa [he] using hu

/-- The centers with small total shallow weight in every member of B. -/
theorem centers_of_growth [Fintype V] {n : ℕ} (hL : L.Bounds n) {s : ℝ} (hd : Disjoint R Z)
    (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    (hd' : (Δ : ℝ) + 1 ≤ s ^ (0.0001 : ℝ)) (B : I → Finset V)
    (hb : ∀ i, ((B i).card : ℝ) ≤ s ^ (2.1437 : ℝ))
    (hb' : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ s ^ (2.1437 : ℝ))
    {j₀ j₁ j₂ : ℕ}
    (hq : ∀ x, ((L.ball x j₀).card : ℝ) ≤ s ^ (2.1418 : ℝ))
    (he : ∀ x, s ^ (2.1435 : ℝ) ≤ ((L.ball x j₁).card : ℝ))
    (he' : ∀ x, ((L.ball x j₁).card : ℝ) ≤ s ^ (2.3 : ℝ))
    (hr : ∀ x, ((L.ball x j₂).card : ℝ) ≤ s ^ (1.974 : ℝ)) :
    ∃ C : Finset R, (∀ x ∈ C, ∀ y ∈ C, y ∈ L.ball x j₀ → x = y) ∧
      (∀ y, ∃ x ∈ L.ball y j₁, x ∈ C) ∧
      ∀ i, ∑ y ∈ L.shallow j₂ C, L.markWeight (B i) y ≤ s ^ (1.9751 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  let w (i : I) := L.centerWeight j₂ (B i)
  have hc (x) : ((L.covered j₂ x).card : ℝ) ≤ s ^ (1.9741 : ℝ) := by
    refine (L.covered_card hL hr x).trans ?_
    refine (mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp, show (1.974 : ℝ) + 0.0001 = 1.9741 by norm_num]
  have hw (i x) : w i x ≤ s ^ (1.9741 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hc x)
  have hw₁ (i) : ∑ x, w i x ≤ s ^ (4.1177 : ℝ) := by
    have hh := sum_inter _ (B i) (L.covered_multiplicity hd (by positivity) hr)
    simp_rw [inter_comm (B i)] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right (hb i) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hp, show (2.1437 : ℝ) + 1.974 = 4.1177 by norm_num]
  have hw₂ (i) : ((support (w i)).card : ℝ) ≤ s ^ (5 : ℝ) :=
    (support_le (fun x => (L.covered j₂ x ∩ B i).card)).trans
      ((hw₁ i).trans (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)))
  have hw₃ (x) : ((univ.filter fun i => w i x ≠ 0).card : ℝ) ≤ s ^ (5 : ℝ) := by
    refine (support_le (fun i => (L.covered j₂ x ∩ B i).card)).trans ?_
    refine (sum_inter B _ hb').trans ((mul_le_mul_of_nonneg_right (hc x) (by positivity)).trans ?_)
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  obtain ⟨C, h₀, h₁, h₂⟩ := Chvatal.V49.Marks.centers_scaled (fun x => L.ball x j₀) (fun x => L.ball x j₁) w
    hs h (fun _ _ => L.symm) (fun _ _ => L.symm) hq he he'
    (fun _ _ => Nat.cast_nonneg _) hw hw₁ hw₂ hw₃
  exact ⟨C, h₀, h₁, fun i => (L.weight_bound hd (B i) _ _).trans (h₂ i).le⟩

end Chvatal.V49.Marks.Paths

end

/-!
# Separated centers with weighted shallow neighborhoods

The radii come from Section 8.3. We use the lower growth of
balls up to radius 2.3 times the logarithmic scale, and the
upper growth for the remaining depth after the shallow region.
-/

noncomputable section

namespace Chvatal.V49.Marks

open Finset SimpleGraph Quant
open scoped Classical

def scale (s : ℕ) : ℝ := Real.log s / Real.log δ₀
def nearRadius (s : ℕ) : ℕ := ⌊2.1385 * scale s⌋₊
def coverRadius (s : ℕ) : ℕ := ⌈2.2915 * scale s⌉₊
def shallowRadius (s : ℕ) : ℕ := ⌊1.971 * scale s⌋₊

variable {s : ℕ}

theorem scale_eq (hs : 1 ≤ s) : (δ₀ : ℝ) ^ scale s = s := by
  have hd' : (1 : ℝ) < δ₀ := by norm_num [δ₀]
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  rw [scale,Real.rpow_def_of_pos (zero_lt_one.trans hd'),
    mul_div_cancel₀ _ (Real.log_pos hd').ne',Real.exp_log hp]

theorem scale_mul (hs : 1 ≤ s) (x : ℝ) :
    (δ₀ : ℝ) ^ (scale s * x) = (s : ℝ) ^ x := by
  rw [Real.rpow_mul (by positivity),scale_eq hs]

namespace Paths

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} (L : Paths G R Z)

/-- The properties of the centers used to construct the rooted trees. -/
structure Centers (s : ℕ) (B : I → Finset V) where
  chosen : Finset R
  separated : ∀ x ∈ chosen, ∀ y ∈ chosen, y ∈ L.ball x (nearRadius s) → x = y
  covers : ∀ y, ∃ x ∈ L.ball y (coverRadius s), x ∈ chosen
  shallow_bound : ∀ i, ∑ y ∈ L.shallow (shallowRadius s) chosen, L.markWeight (B i) y ≤
    (s : ℝ) ^ (1.9751 : ℝ)
  inner : ∀ x, s ≤ (L.ball x (nearRadius s / 2)).card
  outer : ∀ x, ((L.ball x (coverRadius s - shallowRadius s)).card : ℝ) ≤
    (s : ℝ) ^ (0.3211 : ℝ)
  depth : (coverRadius s : ℝ) ≤ 2.3 * scale s

theorem centers [Fintype I] (hL : L.Bounds s) (hdis : Disjoint R Z)
    (hs : 1 ≤ (s : ℝ)) (ht : 100000 ≤ scale s)
    (B : I → Finset V) (hb : ∀ i, ((B i).card : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ))
    (hb' : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (2.1437 : ℝ)) :
    Nonempty (L.Centers s B) := by
  have hs₁ : 1 ≤ s := by exact_mod_cast hs
  have hd₂ : 1 ≤ (δ₀ : ℝ) := by norm_num [δ₀]
  have hd' : (Δ : ℝ) + 1 ≤ (s : ℝ) ^ (0.0001 : ℝ) := by
    rw [← scale_mul hs₁]
    have hh : (10 : ℕ) ≤ scale s * (0.0001 : ℝ) := by push_cast; linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hd₂ hh)
    rw [Real.rpow_natCast]
    norm_num [δ₀, Δ]
  have h : 1000000 ≤ (s : ℝ) ^ (0.0001 : ℝ) := le_trans (by norm_num [Δ]) hd'
  have ht' : 0 ≤ scale s := by linarith
  have h₀ : (nearRadius s : ℝ) ≤ 2.1385 * scale s := Nat.floor_le (by positivity)
  have h₀' : 2.1385 * scale s < (nearRadius s : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ : 2.2915 * scale s ≤ (coverRadius s : ℝ) := Nat.le_ceil _
  have h₁' : (coverRadius s : ℝ) < 2.2915 * scale s + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₂ : (shallowRadius s : ℝ) ≤ 1.971 * scale s := Nat.floor_le (by positivity)
  have h₂' : 1.971 * scale s < (shallowRadius s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu {n : ℕ} (hn : (n : ℝ) ≤ 2.3 * scale s)
      {t : ℝ} (ht : 1.0015 * (n : ℝ) ≤ scale s * t) (x) :
      ((L.ball x n).card : ℝ) ≤ (s : ℝ) ^ t := by
    refine (L.growth hL x n (scale_eq hs₁) hn).2.trans ?_
    rw [← scale_mul hs₁]
    exact Real.rpow_le_rpow_of_exponent_le hd₂ ht
  have hl {n : ℕ} (hn : (n : ℝ) ≤ 2.3 * scale s)
      {t : ℝ} (ht : scale s * t ≤ 0.9355 * (n : ℝ)) (x) :
      (s : ℝ) ^ t ≤ ((L.ball x n).card : ℝ) := by
    refine le_trans ?_ (L.growth hL x n (scale_eq hs₁) hn).1
    rw [← scale_mul hs₁]
    exact Real.rpow_le_rpow_of_exponent_le hd₂ ht
  have hr : (coverRadius s : ℝ) ≤ 2.3 * scale s := by linarith
  obtain ⟨C, hc, he, hw⟩ := L.centers_of_growth hL hdis hs h hd' B hb hb'
    (j₀ := nearRadius s) (j₁ := coverRadius s) (j₂ := shallowRadius s)
    (hu (by linarith) (by linarith)) (hl hr (by linarith)) (hu hr (by linarith))
    (hu (by linarith) (by linarith))
  refine ⟨C, hc, he, hw, ?_, ?_, hr⟩
  · intro x
    have hu₀ : ((nearRadius s / 2 : ℕ) : ℝ) ≤ nearRadius s :=
      Nat.cast_le.mpr (Nat.div_le_self _ _)
    have hl₀ : (nearRadius s : ℝ) ≤ 2 * ((nearRadius s / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show nearRadius s ≤ 2 * (nearRadius s / 2) + 1 by omega)
    have hh := hl (n := nearRadius s / 2) (t := 1) (by linarith) (by linarith) x
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  · have hle : shallowRadius s ≤ coverRadius s := by
      exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
    apply hu
    · rw [Nat.cast_sub hle]
      linarith
    · rw [Nat.cast_sub hle]
      linarith

end Paths
end Chvatal.V49.Marks

end
end

/- Chvatal.V49.Cells.Thinning -/
section

/-!
# Directed choices with explicit maximum degree and sparsity

The two applications differ in their list sizes, degree bounds
and repetition counts. We first prove the common estimate with
the numerical conditions on these quantities as hypotheses.
-/

noncomputable section

namespace Chvatal.V49.Arcs

open Finset SimpleGraph LocalLemma Thinning Quant
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {R : I → Set V} {g M u : ℕ} {a D d ε : ℝ}

theorem one_step (hd : ∀ x, (G.neighborSet x).ncard ≤ f) (x) :
    (insert x (G.neighborSet x).toFinite.toFinset).card ≤ f + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [← Set.ncard_eq_toFinset_card]
  exact hd x

theorem size (hd : ∀ x, (G.neighborSet x).ncard ≤ f)
    (hi : Fintype.card I ≤ 2) (hg : g ≤ t) (v : V) :
    (scope (allowed G R g ∩ (frame V I g).incident v)).card ≤ 10^54 := by
  let S := insert v (G.neighborSet v).toFinite.toFinset
  let T := S ×ˢ (univ : Finset (I × Fin g))
  have hs : scope (allowed G R g ∩ (frame V I g).incident v) ⊆ T := by
    intro j hj
    obtain ⟨x,hx⟩ := mem_scope.mp hj
    obtain ⟨he,hv⟩ := mem_inter.mp hx
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rcases (frame V I g).mem_incident.mp hv with h | h
    · exact mem_insert.mpr (.inl h)
    · have h' : x = v := h
      exact mem_insert.mpr (.inr ((Set.Finite.mem_toFinset _).mpr
        (h' ▸ (mem_allowed.mp he).2.symm)))
  refine (card_le_card hs).trans ?_
  unfold T
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul (one_step hd v) (Nat.mul_le_mul hi hg)).trans (by norm_num [t,f])

theorem occurrences (hd : ∀ x, (G.neighborSet x).ncard ≤ f) (j : Trial V I g) :
    (testsAt (fun v => scope (allowed G R g ∩ (frame V I g).incident v)) j).card ≤ 10^54 := by
  refine le_trans (card_le_card ?_) ((one_step hd j.1).trans (by norm_num [f]))
  intro v hv
  obtain ⟨x,hx⟩ := mem_scope.mp (mem_filter.mp hv).2
  obtain ⟨he,hv⟩ := mem_inter.mp hx
  rcases (frame V I g).mem_incident.mp hv with h | h
  · exact mem_insert.mpr (.inl h.symm)
  · have h' : x = v := h
    exact mem_insert.mpr (.inr ((Set.Finite.mem_toFinset _).mpr (h' ▸ (mem_allowed.mp he).2)))

theorem choose (hi : Fintype.card I ≤ 2) (hg : g ≤ t)
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (ha : 0 < a)
    (hl : ∀ x i, a ≤ (eligible G R x i).ncard)
    (hdeg : ∀ v, ((G.neighborSet v).ncard : ℝ) ≤ D) (hD : D ≤ f)
    (hs : ∀ X : Finset V, X.card ≤ M →
      ((G.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card)
    (hd₁ : 25 * 10^6 ≤ d) (hd₂ : d ≤ 3 * 10^19) (hu : 2 ≤ u)
    (h₁ : Fintype.card I * (g : ℝ) + D * (g * (1 / a)) ≤ d)
    (h₂ : (2 * g / a) * (γ * f) ≤ ε) (h₃ : 500 * g / a ≤ 7 / 10^12)
    (he : 0 ≤ ε) (hr : d * (3 * ε / u) ^ u ≤ 0.09) :
    ∃ x : Trial V I g → V, Selected G R g M x (1.007 * d) (u + 1) := by
  have h (x i) : 0 < (eligible G R x i).ncard := Nat.cast_pos.mp (ha.trans_le (hl x i))
  let law := uniformHeads G R g h
  have hdegree (v) : (G.neighborSet v).ncard ≤ f := Nat.cast_le.mp ((hdeg v).trans hD)
  have he' (X : Finset V) (hx : X.card ≤ M) :
      expected law (allowed G R g ∩ (frame V I g).inside X) ≤ ε * X.card := by
    refine (internal (h := h) hd ha hl X).trans ?_
    have hp : 0 ≤ 2 * g / a := by positivity
    refine (mul_le_mul_of_nonneg_left (hs X hx) hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)
  have hmean (v) :
      expected law (allowed G R g ∩ (frame V I g).incident v) ≤ d :=
    (degree (h := h) hd ha hl hdeg v).trans h₁
  obtain ⟨x,hx,hx',hX⟩ := Trials.trials law (frame V I g) (allowed G R g) hd₁ hd₂ hu he hr
    (fun e he => (mem_allowed.mp he).2.ne) hmean (size hdegree hi hg) (occurrences hdegree) he'
    (fun X _ ht => (tiny (h := h) hd ha hl X ht).trans (mul_le_mul_of_nonneg_right h₃ (by positivity)))
  have hh (j) : x j ∈ R j.2.1 ∧ G.Adj j.1 (x j) := eligible_of_pos (hx j)
  have hc (E : Finset (Trial V I g × V)) :
      (draw x ∩ (allowed G R g ∩ E)).card =
        (univ.filter fun j => (j,x j) ∈ E).card := by
    rw [count_draw]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_inter,mem_allowed,hh]
  refine ⟨x,hh,?_,?_⟩
  · intro v
    have hu := (abs_le.mp (hx' v)).2
    have ht := hmean v
    unfold Trials.hits at hu
    rw [hc] at hu
    simp only [Frame.mem_incident,frame,arcs] at hu ht
    linarith only [hu,ht]
  · intro X hX'
    have h' := hX X hX'
    rw [hc] at h'
    simp only [Frame.mem_inside,frame,arcs] at h'
    exact_mod_cast h'

end Chvatal.V49.Arcs

end

/-! # The two numerical applications of the arc estimate -/

noncomputable section

namespace Chvatal.V49.Arcs

open Finset SimpleGraph LocalLemma Thinning Quant
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {R : I → Set V} {M : ℕ}

theorem rotation (hi : Fintype.card I ≤ 2)
    (hd : Pairwise fun i j => Disjoint (R i) (R j))
    (hl : ∀ x i, β * f ≤ ((R i ∩ G.neighborSet x).ncard : ℝ))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ f)
    (hs : ∀ X : Finset V, X.card ≤ M →
      ((G.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    ∃ x : Trial V I t → V, Selected G R t M x (28 * t) 11 := by
  obtain ⟨x,hx,hv,hX⟩ := choose (d := 27 * t) (u := 10) (a := β * f) (D := f) (ε := 0.017)
    hi (le_refl t) hd (by norm_num [β,f]) hl (fun v => Nat.cast_le.mpr (hdeg v)) le_rfl hs
    (by norm_num [t]) (by norm_num [t]) (by decide)
    (by
      have hh : (Fintype.card I : ℝ) ≤ 2 := by exact_mod_cast hi
      norm_num [t,f,β]
      linarith)
    (by norm_num [t,f,β,γ]) (by norm_num [t,f,β]) (by norm_num) (by norm_num [t])
  refine ⟨x,hx,fun v => (hv v).trans (by norm_num [t]),?_⟩
  simpa only [show ((10 : ℕ) : ℝ) + 1 = 11 by norm_num] using hX

def g : ℕ := 2 * 10^16

theorem private_trees (hi : Fintype.card I = 1)
    (hl : ∀ x i, 0.3 * f ≤ ((R i ∩ G.neighborSet x).ncard : ℝ))
    (hdeg : ∀ v, ((G.neighborSet v).ncard : ℝ) ≤ 0.363 * f)
    (hs : ∀ X : Finset V, X.card ≤ M →
      ((G.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    ∃ x : Trial V I g → V, Selected G R g M x (2.23 * g) 5 := by
  have hd : Pairwise fun i j => Disjoint (R i) (R j) := by
    obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hi
    exact fun i j hij => (hij ((ha i).trans (ha j).symm)).elim
  obtain ⟨x,hx,hv,hX⟩ := choose (g := g) (d := 2.21 * g) (u := 4) (a := 0.3 * f)
    (D := 0.363 * f) (ε := 4.54 / 10^5)
    (by omega) (by norm_num [g,t]) hd (by norm_num [f]) hl hdeg (by norm_num [f]) hs
    (by norm_num [g]) (by norm_num [g]) (by decide) (by norm_num [hi,g,f])
    (by norm_num [g,f,γ]) (by norm_num [g,f]) (by norm_num) (by norm_num [g])
  refine ⟨x,hx,fun v => (hv v).trans (by norm_num [g]),?_⟩
  simpa only [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] using hX

end Chvatal.V49.Arcs

end
end

/- Chvatal.V49.FirstCover -/
section

/-!
# Joining paths in a first-level module

Work in the host so that a path may visit several modules. Every
addition joins two paths by their ends in Y. This preserves evenness
of the total degree in Y, every old edge, and every neighbor set
outside Y. Isolated vertices in Y may be joined twice.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands Finset
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {Y : Set V}

def Joined (G H : SimpleGraph V) (Y : Set V) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, Tip H x → Tip H y → G.Adj x y → H.Reachable x y

abbrev Ends (H : SimpleGraph V) (Y : Set V) :=
  Σ x : Y, Fin (2 - (H.neighborSet x.val).ncard)

def position (i : Ends H Y) : V := i.1.val

theorem at_tip (i : Ends H Y) : Tip H (position i) := by
  have hh := i.2.isLt
  unfold position Tip
  omega

variable [Fintype V]

def total (H : SimpleGraph V) (Y : Set V) :=
  ∑ x : Y, (H.neighborSet x.val).ncard

theorem even_ends (hd : Linear H) (he : Even (total H Y)) : Even (Nat.card (Ends H Y)) := by
  have hh : Nat.card (Ends H Y) + total H Y = Fintype.card Y * 2 := by
    unfold Ends
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, total, ← sum_add_distrib]
    simp only [Fintype.card_fin, Nat.sub_add_cancel (hd _), sum_const, card_univ, smul_eq_mul]
  rw [Nat.even_iff] at he ⊢
  omega

private theorem hit_sum {x : V} (hx : x ∈ Y) : ∑ z : Y, hit z.val x = 1 := by
  let v : Y := ⟨x,hx⟩
  rw [sum_eq_single v]
  · exact hit_self _
  · intro y _ h
    exact hit_zero (fun he => h (Subtype.ext he))
  · simp

theorem grow {x y : V} (hx : x ∈ Y) (hy : y ∈ Y)
    (e : G.Adj x y) (hd : Linear H) (he : Even (total H Y))
    (ht : Tip H x) (ht' : Tip H y) (hn : ¬ H.Reachable x y) :
    Linear (H ⊔ edge x y) ∧ Even (total (H ⊔ edge x y) Y) := by
  have hh (v) := add_degree e.ne (fun h => hn h.reachable) v
  constructor
  · intro v
    rw [hh]
    by_cases h : v = x
    · subst v
      rw [hit_self,hit_zero e.ne]
      unfold Tip at ht
      omega
    by_cases h' : v = y
    · subst v
      rw [hit_self,hit_zero e.ne.symm]
      unfold Tip at ht'
      omega
    rw [hit_zero h,hit_zero h']
    simpa using hd v
  · unfold total at he ⊢
    simp_rw [hh, sum_add_distrib, hit_sum hx, hit_sum hy]
    exact he.add (by decide : Even (1+1 : ℕ))

theorem join (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H) (he : Even (total H Y)) :
    ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      (∀ x ∉ Y, K.neighborSet x = H.neighborSet x) ∧
      Even (Nat.card (Ends K Y)) ∧ Joined G K Y := by
  let T := {K : SimpleGraph V | H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
    (∀ x ∉ Y, K.neighborSet x = H.neighborSet x) ∧ Even (total K Y)}
  have ht : T.Nonempty := ⟨H, le_rfl,h,ha,hd,fun _ _ => rfl,he⟩
  obtain ⟨K, ⟨hk,kg,ka,kd,ko,ke⟩,maximal⟩ := T.toFinite.exists_maximal ht
  refine ⟨K,hk,kg,ka,kd,ko,even_ends kd ke,?_⟩
  intro x hx y hy kx ky e
  by_contra hn
  obtain ⟨hd',he'⟩ := grow hx hy e kd ke kx ky hn
  have hh : K ⊔ edge x y ∈ T := by
    refine ⟨hk.trans le_sup_left,sup_le kg ((edge_le_iff _).mpr (.inr e)),
      ka.sup_edge_of_not_reachable hn,hd',?_,he'⟩
    intro z hz
    rw [add_neighbors _ (fun h : z = x => hz (h.symm ▸ hx)) (fun h : z = y => hz (h.symm ▸ hy))]
    exact ko _ hz
  have he : edge x y ≤ K := le_sup_right.trans (maximal hh le_sup_left)
  exact hn (((edge_le_iff K).mp he).resolve_left e.ne).reachable

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstHall -/
section

/-!
# Hall assignments in the first level

Assign several distinct private neighbors to every index. An index
can be a root or a named end, so the position map need not be injective.
For the roots the assignment gives the disjoint stars of Step 1.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Finset
open scoped Classical

variable {V A I : Type*} [Finite V] [Finite A] [Finite I]
    {G : SimpleGraph V} {R W : Set V} {p : ℕ}

theorem assign (G : SimpleGraph V) (x : A → V) (R : Set V) (I : Type*) [Finite I]
    (h : ∀ X : Set A, Nat.card I * X.ncard ≤ (R ∩ neighbors G (x '' X)).ncard) :
    ∃ f : A × I ↪ R, ∀ u, G.Adj (x u.1) (f u).val := by
  let L (u : A × I) := {r : R | G.Adj (x u.1) r.val}.toFinite.toFinset
  have hall (B : Finset (A × I)) : B.card ≤ (B.biUnion L).card := by
    let X := Prod.fst '' (↑B : Set (A × I))
    have hb : (↑B : Set (A × I)) ⊆ X ×ˢ (Set.univ : Set I) :=
      fun z hz => ⟨⟨z,hz,rfl⟩,Set.mem_univ _⟩
    have hc : B.card ≤ Nat.card I * X.ncard := by
      have hh := Set.ncard_le_ncard hb
      rwa [Set.ncard_coe_finset,Set.ncard_prod,Set.ncard_univ,mul_comm] at hh
    have hs : R ∩ neighbors G (x '' X) ⊆ Subtype.val '' (↑(B.biUnion L) : Set R) := by
      rintro r ⟨hr,_,⟨_,⟨u,hu,rfl⟩,rfl⟩,ha⟩
      exact ⟨⟨r,hr⟩,mem_biUnion.mpr ⟨u,hu,(Set.Finite.mem_toFinset _).mpr ha⟩,rfl⟩
    refine hc.trans ((h X).trans ((Set.ncard_le_ncard hs).trans ?_))
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨⟨f,hi⟩,fun u => ?_⟩
  exact (Set.Finite.mem_toFinset {r : R | G.Adj (x u.1) r.val}.toFinite).mp (hf u)

omit [Finite V] in
/-- A star of size p at every mark, with all assigned leaves in W. -/
theorem stars [Fintype V] (hd : Disjoint R W)
    (h : ∀ X : Set V, X ⊆ R → p * X.ncard ≤ (W ∩ neighbors G X).ncard) :
    Cells.PrivateTrees G R W p := by
  have hh (X : Set R) :
      Nat.card (Fin p) * X.ncard ≤ (W ∩ neighbors G (Subtype.val '' X)).ncard := by
    have he := h (Subtype.val '' X) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_fin p] at he
  obtain ⟨f,hf⟩ := assign G Subtype.val W (Fin p) hh
  let T : Cells.Branching G R R W p :=
    ⟨f.trans (Function.Embedding.subtype W),fun u => (f u).property,hf,hd⟩
  refine ⟨fun q => T.tree q 1,fun _ => rfl,T.apart _,fun _ => T.contained _ _,?_⟩
  intro q
  apply Nat.cast_le.mpr
  have hz : ∀ n < 1, ∀ x, T.Reach q n x → x ∈ R := by
    intro n hn x hx
    obtain rfl : n = 0 := by omega
    exact (show x = q.val from hx).symm ▸ q.property
  simpa only [pow_one] using T.leaves q hz

/-- The leaf requirement Λ in the first level. -/
def leaves : ℕ := 38 * 10^41

theorem first_hall (hd : Disjoint R W)
    (h : ∀ X : Set V, X ⊆ R → leaves * X.ncard ≤ (W ∩ neighbors G X).ncard) :
    Cells.PrivateTrees G R W leaves := by
  let := Fintype.ofFinite V
  exact stars hd h

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstMatch -/
section

/-!
# Attaching first-level ends to distinct roots

For each set of end incidences, choose one representative from every
component it meets. At most two incidences belong to each component,
including at a singleton. The representative positions are independent.
Fourfold expansion therefore provides two distinct choices per incidence.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {Y R : Set V}

omit [Fintype V] in
private theorem unique_at {i j : Ends H Y} (he : position i = position j)
    (hp : 0 < (H.neighborSet (position i)).ncard) : i = j := by
  obtain ⟨x,a⟩ := i
  obtain ⟨y,b⟩ := j
  obtain rfl : x = y := Subtype.ext he
  change 0 < (H.neighborSet x.val).ncard at hp
  have hh : a = b := by
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  rw [hh]

theorem at_most_two (hd : Linear H) (i : Ends H Y) :
    {j : Ends H Y | H.Reachable (position i) (position j)}.ncard ≤ 2 := by
  by_cases hn : ∃ j : Ends H Y, H.Reachable (position i) (position j) ∧ position i ≠ position j
  · obtain ⟨j,hj,hij⟩ := hn
    have h₁ := (Set.ncard_pos (s := H.neighborSet (position i))).mpr
      (hj.nonempty_neighborSet_left hij)
    have h₂ := (Set.ncard_pos (s := H.neighborSet (position j))).mpr
      (hj.symm.nonempty_neighborSet_left hij.symm)
    refine (Set.ncard_le_ncard (t := {i,j}) ?_).trans_eq
      (Set.ncard_pair (fun he => hij (congrArg position he)))
    intro z hz
    rcases hd.tips (at_tip i) (at_tip j) (at_tip z) hij hj hz with he | he
    · exact .inl (unique_at he.symm h₁).symm
    · exact .inr (unique_at he.symm h₂).symm
  · let f := @Sigma.mk Y (fun x => Fin (2 - (H.neighborSet x.val).ncard)) i.1
    have hh : {j : Ends H Y | H.Reachable (position i) (position j)} ⊆ Set.range f := by
      rintro ⟨y,j⟩ hy
      obtain rfl : y = i.1 := Subtype.ext
        (show position i = y.val from Classical.byContradiction fun h => hn ⟨⟨y,j⟩,hy,h⟩).symm
      exact ⟨j,rfl⟩
    have hi : Function.Injective f := fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
    refine (Set.ncard_le_ncard hh).trans ?_
    rw [Set.ncard_range_of_injective hi,Nat.card_fin]
    omega

def Expands (G : SimpleGraph V) (Y R : Set V) : Prop :=
  ∀ I : Set V, I ⊆ Y → G.IsIndepSet I → 4 * I.ncard ≤ (R ∩ neighbors G I).ncard

theorem offers (hd : Linear H) (h : Joined G H Y) (he : Expands G Y R)
    (X : Set (Ends H Y)) :
    Nat.card Bool * X.ncard ≤ (R ∩ neighbors G (position '' X)).ncard := by
  let c (i : Ends H Y) := H.connectedComponentMk (position i)
  let C := c '' X
  have rep (k : C) : ∃ i ∈ X, c i = k.val := k.property
  choose r hr hc using rep
  let a (k : C) := position (r k)
  have hi : Function.Injective a := fun k j he =>
    Subtype.ext ((hc k).symm.trans ((congrArg H.connectedComponentMk he).trans (hc j)))
  have hs : Set.range a ⊆ position '' X := by
    rintro _ ⟨k,rfl⟩
    exact ⟨_,hr k,rfl⟩
  have hh : Set.range a ⊆ Y := by
    rintro _ ⟨k,rfl⟩
    exact (r k).1.property
  have ind : G.IsIndepSet (Set.range a) := by
    apply G.isIndepSet_iff.mpr
    rintro _ ⟨k,rfl⟩ _ ⟨j,rfl⟩ hne e
    have hr := h _ (r k).1.property _ (r j).1.property (at_tip _) (at_tip _) e
    have hkj : k = j :=
      Subtype.ext ((hc k).symm.trans ((ConnectedComponent.sound hr).trans (hc j)))
    exact hne (congrArg a hkj)
  have hl : X ⊆ ⋃ k : C, {i : Ends H Y | H.Reachable (position (r k)) (position i)} := by
    intro i hi
    let k : C := ⟨c i,i,hi,rfl⟩
    exact Set.mem_iUnion.mpr ⟨k,ConnectedComponent.exact (hc k)⟩
  have hu : X.ncard ≤ Nat.card C * 2 := by
    refine (Set.ncard_le_ncard hl).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
    refine (sum_le_sum (fun k _ => at_most_two hd (r k))).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  refine le_trans ?_ ((he _ hh ind).trans (Set.ncard_le_ncard ?_))
  · rw [Set.ncard_range_of_injective hi, show Nat.card Bool = 2 by simp]
    omega
  · rintro x ⟨hx,y,hy,hyx⟩
    exact ⟨hx,y,hs hy,hyx⟩

theorem matching (hd : Linear H) (hj : Joined G H Y) (he : Expands G Y R)
    (ht : Tough (G.induce R) 2) (hr : Even R.ncard) (hn : Even (Nat.card (Ends H Y))) :
    ∃ (f : Ends H Y ↪ R) (M : (G.induce R).Subgraph),
      (∀ i, G.Adj (position i) (f i).val) ∧ M.IsMatching ∧ M.verts = (Set.range f)ᶜ := by
  obtain ⟨g,hg⟩ := assign G position R Bool (offers hd hj he)
  obtain ⟨b,M,hm,hM⟩ := matchChoices ht hr hn g.injective
  let f : Ends H Y ↪ R :=
    ⟨fun i => g (i,b i),fun _ _ h => (Prod.mk.inj (g.injective h)).1⟩
  exact ⟨f,M,fun i => hg (i,b i),hm,hM⟩

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstLinks -/
section

/-!
# Edges chosen at first-level roots

The end-to-root edges may share their end when a path is trivial.
On the root side their ends are distinct. All remaining roots use the
matching inside the induced graph.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {Y R : Set V} (f : Ends H Y ↪ R)

def links (dis : Disjoint Y R) : SimpleGraph V where
  Adj x y := ∃ i, (position i = x ∧ (f i).val = y) ∨ (position i = y ∧ (f i).val = x)
  symm := by
    constructor
    rintro x y ⟨i,h⟩
    exact ⟨i,h.symm⟩
  loopless := by
    constructor
    rintro x ⟨i,h | h⟩
    · exact Set.disjoint_left.mp dis (show x ∈ Y from h.1 ▸ i.1.property)
        (h.2 ▸ (f i).property)
    · exact Set.disjoint_left.mp dis (show x ∈ Y from h.1 ▸ i.1.property)
        (h.2 ▸ (f i).property)

theorem links_sub (dis : Disjoint Y R) (a : ∀ i, G.Adj (position i) (f i).val) :
    links f dis ≤ G := by
  rintro x y ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact a i
  · exact (a i).symm

theorem links_at_end (dis : Disjoint Y R) (x : Y) :
    ((links f dis).neighborSet x.val).ncard = 2 - (H.neighborSet x.val).ncard := by
  let g (j : Fin (2 - (H.neighborSet x.val).ncard)) := (f ⟨x,j⟩).val
  have hi : Function.Injective g := fun _ _ he =>
    eq_of_heq (Sigma.mk.inj (f.injective (Subtype.ext he))).2
  have he : (links f dis).neighborSet x.val = Set.range g := by
    ext y
    constructor
    · rintro ⟨⟨z,i⟩,⟨hz,rfl⟩ | ⟨_,hz⟩⟩
      · obtain rfl : z = x := Subtype.ext hz
        exact ⟨i,rfl⟩
      · exact (Set.disjoint_left.mp dis x.property (hz ▸ (f ⟨z,i⟩).property)).elim
    · rintro ⟨j,rfl⟩
      exact ⟨⟨x,j⟩,.inl ⟨rfl,rfl⟩⟩
  rw [he,Set.ncard_range_of_injective hi,Nat.card_fin]

theorem links_at_root (dis : Disjoint Y R) (r : R) :
    ((links f dis).neighborSet r.val).ncard = if r ∈ Set.range f then 1 else 0 := by
  have hh (x : V) (hx : x ∈ (links f dis).neighborSet r.val) : ∃ i, f i = r ∧ position i = x := by
    obtain ⟨i, ⟨h,_⟩ | ⟨he,h⟩⟩ := hx
    · exact (Set.disjoint_left.mp dis (show r.val ∈ Y from h ▸ i.1.property) r.property).elim
    · exact ⟨i,Subtype.ext h,he⟩
  split
  · next hr =>
    obtain ⟨i,rfl⟩ := hr
    have he : (links f dis).neighborSet (f i).val = {position i} := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,hj'⟩ := hh _ hx
        obtain rfl := f.injective hj
        exact hj'.symm
      · rintro rfl
        exact ⟨i,.inr ⟨rfl,rfl⟩⟩
    rw [he,Set.ncard_singleton]
  · next hr =>
    have he : (links f dis).neighborSet r.val = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := hh _ hx
      exact hr ⟨i,hi⟩
    rw [he,Set.ncard_empty]

def rest (M : (G.induce R).Subgraph) :=
  M.spanningCoe.map (Function.Embedding.subtype R)

variable {M : (G.induce R).Subgraph}

theorem rest_sub (M : (G.induce R).Subgraph) : rest M ≤ G := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj (Function.Embedding.subtype R) _ _ _).mp he
  exact M.adj_sub h

theorem rest_in {x y : V} (h : (rest M).Adj x y) : x ∈ R := by
  obtain ⟨u,_,_,rfl,_⟩ := (map_adj (Function.Embedding.subtype R) _ _ _).mp h
  exact u.property

theorem root_count [Finite V] (dis : Disjoint Y R)
    (hm : M.IsMatching) (hv : M.verts = (Set.range f)ᶜ) (r : R) :
    ((links f dis ⊔ rest M).neighborSet r.val).ncard = 1 := by
  let e := Function.Embedding.subtype R
  have hd {x y} (h : (links f dis).Adj x y) : ¬ (rest M).Adj x y := by
    intro he
    obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    · exact Set.disjoint_left.mp dis i.1.property (rest_in he)
    · exact Set.disjoint_left.mp dis i.1.property (rest_in he.symm)
  rw [disjoint_degree hd, links_at_root]
  change _ + ((M.spanningCoe.map e).neighborSet (e r)).ncard = _
  rw [neighborSet_map,Set.ncard_image_of_injective _ e.injective,matching_degree hm,hv,
    Set.mem_compl_iff]
  split <;> simp_all only [zero_add, add_zero]

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstAttach -/
section

/-!
# Forest extension by the matches at level one

Each new edge is incident to a root and every root has final degree
one. Hence adding all the edges cannot create a cycle.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Finite V] {G H L K : SimpleGraph V} {Y R : Set V}

private theorem no_route (hk : K ≤ L) {x y : V} (he : L.Adj x y)
    (ht : Tip L x) (hne : ¬ K.Adj x y) : ¬ K.Reachable x y := by
  intro hr
  obtain ⟨z,hz⟩ := hr.nonempty_neighborSet_left he.ne
  have hh : z = y := Set.ncard_le_one_iff_subsingleton.mp ht (hk hz) he
  exact hne (hh ▸ hz)

theorem acyclic_extension (h : H.IsAcyclic) (hd : H ≤ L)
    (ht : ∀ x y, L.Adj x y → ¬ H.Adj x y → Tip L x ∨ Tip L y) : L.IsAcyclic := by
  let T := {K : SimpleGraph V | H ≤ K ∧ K ≤ L ∧ K.IsAcyclic}
  have hh : T.Nonempty := ⟨H,le_rfl,hd,h⟩
  obtain ⟨K,⟨hk,kl,ka⟩,maximal⟩ := T.toFinite.exists_maximal hh
  apply ka.anti
  intro x y he
  by_contra hn
  have hre : ¬ K.Reachable x y := by
    rcases ht x y he (fun e => hn (hk e)) with h | h
    · exact no_route kl he h hn
    · exact fun h' => no_route kl he.symm h (fun e => hn e.symm) h'.symm
  have hnew : K ⊔ edge x y ∈ T := ⟨hk.trans le_sup_left,
    sup_le kl ((edge_le_iff _).mpr (.inr he)), ka.sup_edge_of_not_reachable hre⟩
  have he' : edge x y ≤ K := le_sup_right.trans (maximal hnew le_sup_left)
  exact hn (((edge_le_iff K).mp he').resolve_left he.ne)

theorem attach (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H)
    (dis : Disjoint Y R) (empty : ∀ x ∈ R, H.neighborSet x = ∅)
    (f : Ends H Y ↪ R) (M : (G.induce R).Subgraph)
    (a : ∀ i, G.Adj (position i) (f i).val) (hm : M.IsMatching)
    (hv : M.verts = (Set.range f)ᶜ) :
    ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      (∀ x ∈ Y, (K.neighborSet x).ncard = 2) ∧ (∀ x ∈ R, (K.neighborSet x).ncard = 1) ∧
      ∀ x ∉ Y ∪ R, K.neighborSet x = H.neighborSet x := by
  let K := H ⊔ (links f dis ⊔ rest M)
  have old {x y} (e : H.Adj x y) : x ∉ R := by
    intro hx
    have hh : y ∈ H.neighborSet x := e
    rw [empty x hx] at hh
    exact hh
  have root (x) (hx : x ∈ R) : (K.neighborSet x).ncard = 1 := by
    unfold K
    rw [neighborSet_sup,empty x hx,Set.empty_union]
    exact root_count f dis hm hv ⟨x,hx⟩
  have elsewhere (x) (hx : x ∉ Y ∪ R) : K.neighborSet x = H.neighborSet x := by
    ext y
    refine ⟨?_,fun e => .inl e⟩
    rintro (e | ⟨i,⟨rfl,_⟩ | ⟨_,rfl⟩⟩ | e)
    · exact e
    · exact (hx (.inl i.1.property)).elim
    · exact (hx (.inr (f i).property)).elim
    · exact (hx (.inr (rest_in e))).elim
  have fill (x) (hx : x ∈ Y) : (K.neighborSet x).ncard = 2 := by
    have hr : x ∉ R := Set.disjoint_left.mp dis hx
    have he : (rest M).neighborSet x = ∅ := Set.eq_empty_of_forall_notMem
      fun _ h => hr (rest_in h)
    have hdis : Disjoint (H.neighborSet x) ((links f dis).neighborSet x) := by
      apply Set.disjoint_left.mpr
      rintro y hy ⟨i,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
      · exact old (Adj.symm hy) (f i).property
      · exact hr (f i).property
    unfold K
    rw [neighborSet_sup, neighborSet_sup,he,Set.union_empty,Set.ncard_union_eq hdis,
      links_at_end f dis ⟨x,hx⟩]
    exact Nat.add_sub_of_le (hd x)
  refine ⟨K,le_sup_left,sup_le h (sup_le (links_sub f dis a) (rest_sub M)),?_,?_,
    fill,root,elsewhere⟩
  · apply acyclic_extension ha le_sup_left
    rintro x y (e | ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | e) hn
    · exact (hn e).elim
    · exact .inr (root _ (f i).property).le
    · exact .inl (root _ (f i).property).le
    · exact .inl (root _ (rest_in e)).le
  · intro x
    by_cases hx : x ∈ Y ∪ R
    · rcases hx with hy | hr
      · exact (fill _ hy).le
      · exact (root _ hr).trans_le (by decide)
    · rw [elsewhere x hx]
      exact hd x

end Chvatal.V49.First

end
end

/- Chvatal.V49.First -/
section

/-!
# A first-level module

At the first level every remaining vertex outside the roots belongs
to the unique core. A maximal set of joins followed by one two-choice
matching suffices. The resulting graph preserves the given forest,
including the designated edge and the previously treated modules.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {G H : SimpleGraph V} {Y R E : Set V}

theorem extend (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H)
    (dis : Disjoint Y R) (empty : ∀ x ∈ R, H.neighborSet x = ∅)
    (he : Even (total H Y)) (hr : Even R.ncard)
    (ht : Tough (G.induce R) 2) (hex : Expands G Y R) :
    ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      (∀ x ∈ Y, (K.neighborSet x).ncard = 2) ∧ (∀ x ∈ R, (K.neighborSet x).ncard = 1) ∧
      ∀ x ∉ Y ∪ R, K.neighborSet x = H.neighborSet x := by
  obtain ⟨J,hj,jg,ja,jd,jo,je,jm⟩ := join h ha hd he
  have jempty (x) (hx : x ∈ R) : J.neighborSet x = ∅ :=
    (jo _ (Set.disjoint_right.mp dis hx)).trans (empty _ hx)
  obtain ⟨f,M,a,hm,hv⟩ := matching jd jm hex ht hr je
  obtain ⟨K,jk,kg,ka,kd,ky,kr,ko⟩ := attach jg ja jd dis jempty f M a hm hv
  exact ⟨K,hj.trans jk,kg,ka,kd,ky,kr,fun x hx =>
    (ko x hx).trans (jo _ (fun h => hx (.inl h)))⟩

theorem even_from_ends (he : Even (E ∩ Y).ncard)
    (hi : ∀ x ∈ Y, (H.neighborSet x).ncard = if x ∈ E then 1 else 0) : Even (total H Y) := by
  have hh : total H Y = (E ∩ Y).ncard := by
    let B : Set Y := {v | v.val ∈ E}
    have heq : Subtype.val '' B = E ∩ Y := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨hv,v.property⟩
      · rintro ⟨hx,hy⟩
        exact ⟨⟨x,hy⟩,hx,rfl⟩
    rw [← heq,Set.ncard_image_of_injective _ Subtype.val_injective]
    have hsum : ∑ v : Y, (if v.val ∈ E then 1 else 0 : ℕ) = B.ncard := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [B]
    exact (sum_congr rfl fun v _ => hi _ v.property).trans hsum
  rwa [hh]

theorem extend_all [Fintype I] (Y R : I → Set V)
    (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H)
    (dis : ∀ i, Disjoint (Y i) (R i))
    (sep : Pairwise fun i j => Disjoint (Y i ∪ R i) (Y j ∪ R j))
    (empty : ∀ i, ∀ x ∈ R i, H.neighborSet x = ∅)
    (he : ∀ i, Even (total H (Y i))) (hr : ∀ i, Even (R i).ncard)
    (ht : ∀ i, Tough (G.induce (R i)) 2) (hex : ∀ i, Expands G (Y i) (R i)) :
    ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      (∀ x ∈ ⋃ i, Y i, (K.neighborSet x).ncard = 2) ∧
      (∀ x ∈ ⋃ i, R i, (K.neighborSet x).ncard = 1) ∧
      ∀ x ∉ (⋃ i, Y i) ∪ (⋃ i, R i), K.neighborSet x = H.neighborSet x := by
  have aux (T : Finset I) : ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      (∀ i ∈ T, ∀ x ∈ Y i, (K.neighborSet x).ncard = 2) ∧
      (∀ i ∈ T, ∀ x ∈ R i, (K.neighborSet x).ncard = 1) ∧
      ∀ x, (∀ i ∈ T, x ∉ Y i ∪ R i) → K.neighborSet x = H.neighborSet x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨H,le_rfl,h,ha,hd,by simp,by simp,fun _ _ => rfl⟩
    | @insert i T hi ih =>
      obtain ⟨J,hj,jg,ja,jd,jy,jr,jo⟩ := ih
      have hh (x) (hx : x ∈ Y i ∪ R i) : J.neighborSet x = H.neighborSet x :=
        jo x (fun j hj => Set.disjoint_left.mp (sep (show i ≠ j from fun he => hi (he.symm ▸ hj))) hx)
      have je : Even (total J (Y i)) := by
        have hsum : total J (Y i) = total H (Y i) :=
          sum_congr rfl (fun x _ => congrArg Set.ncard (hh _ (.inl x.property)))
        rw [hsum]
        exact he i
      obtain ⟨K,jk,kg,ka,kd,ky,kr,ko⟩ := extend jg ja jd (dis i)
        (fun x hx => (hh _ (.inr hx)).trans (empty _ _ hx)) je (hr i) (ht i) (hex i)
      have old (j) (hj : j ∈ T) (x) (hx : x ∈ Y j ∪ R j) :
          K.neighborSet x = J.neighborSet x :=
        ko _ (Set.disjoint_right.mp (sep (show i ≠ j from fun he => hi (he.symm ▸ hj))) hx)
      refine ⟨K,hj.trans jk,kg,ka,kd,?_,?_,?_⟩
      · intro j hj x hx
        rcases mem_insert.mp hj with rfl | hj
        · exact ky x hx
        rw [old j hj x (.inl hx)]
        exact jy j hj x hx
      · intro j hj x hx
        rcases mem_insert.mp hj with rfl | hj
        · exact kr x hx
        rw [old j hj x (.inr hx)]
        exact jr j hj x hx
      · intro x hx
        exact (ko x (hx _ (mem_insert_self _ _))).trans (jo x (fun j hj => hx _ (mem_insert_of_mem hj)))
  obtain ⟨K,hk,kg,ka,kd,ky,kr,ko⟩ := aux univ
  refine ⟨K,hk,kg,ka,kd,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ky i (mem_univ _) x hi
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact kr i (mem_univ _) x hi
  · intro x hx
    apply ko
    rintro i _ (h | h)
    · exact hx (.inl (Set.mem_iUnion.mpr ⟨i,h⟩))
    · exact hx (.inr (Set.mem_iUnion.mpr ⟨i,h⟩))

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstStages -/
section

/-!
# Processing the higher levels while the first level waits

Before adding edges at the first level we must keep track of the
neighbor sets on every waiting vertex. We use the step for higher
levels without requiring degree two outside the higher levels.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands Assembly Sequence Finset
open scoped Classical

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {W : I → Type u} [∀ i, Fintype (W i)]
    {G H : SimpleGraph V} {Z E : Set V}
    {e : ∀ i, W i ↪ V} {A B C : ∀ i, Set (W i)}
    {rel : ∀ i, C i → C i → Prop}

theorem higher (hdis : Pairwise (fun i j ↦ Disjoint (Set.range (e i)) (Set.range (e j))))
    (hs : ∀ i, Set.range (e i) ⊆ Z)
    (hf : ∀ i, Disjoint E (e i '' (A i ∪ B i ∪ C i)))
    (hev : ∀ i, Even (E ∩ Set.range (e i)).ncard)
    (hb : ∀ i, BlockCover G (e i) (A i) (B i) (C i) (rel i))
    (h : H ≤ G) (ha : H.IsAcyclic) (hd : Linear H) (hw : Within H Z)
    (hi : ∀ i x, (H.neighborSet (e i x)).ncard = if e i x ∈ E then 1 else 0) :
    ∃ (K : SimpleGraph V) (T : ∀ i, Set (C i)), H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      Within K Z ∧ (∀ x ∉ ⋃ i, Set.range (e i), K.neighborSet x = H.neighborSet x) ∧
      ∀ i, Even (T i).ncard ∧ (T i).Pairwise (fun x y ↦ ¬ rel i x y) ∧
        ∀ x, (K.neighborSet (e i x)).ncard + (if x ∈ Subtype.val '' T i then 1 else 0) = 2 := by
  have aux (D : Finset I) : ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧ K.IsAcyclic ∧ Linear K ∧
      Within K Z ∧ (∀ x, (∀ i ∈ D, x ∉ Set.range (e i)) → K.neighborSet x = H.neighborSet x) ∧
      ∀ i ∈ D, ∃ S : Set (C i), Even S.ncard ∧ S.Pairwise (fun x y ↦ ¬ rel i x y) ∧
        ∀ x, (K.neighborSet (e i x)).ncard + (if x ∈ Subtype.val '' S then 1 else 0) = 2 := by
    induction D using Finset.induction_on with
    | empty => exact ⟨H,le_rfl,h,ha,hd,hw,fun _ _ => rfl,by simp⟩
    | @insert i D hu ih =>
      obtain ⟨J,hj,jg,ja,jd,jw,jo,jt⟩ := ih
      have jh (x : W i) : J.neighborSet (e i x) = H.neighborSet (e i x) :=
        jo _ (fun j hj => Set.disjoint_left.mp (hdis (show i ≠ j from fun he =>
          hu (he.symm ▸ hj))) ⟨x,rfl⟩)
      obtain ⟨K,S,jk,kg,ka,kd,kw,ko,ks,ke,kp⟩ :=
        extend_step jg ja jd jw (hs i) (fun x => (congrArg Set.ncard (jh x)).trans (hi i x))
          (hf i) (hev i) (hb i)
      refine ⟨K,hj.trans jk,kg,ka,kd,kw,?_,?_⟩
      · intro x hx
        exact (ko x (hx _ (mem_insert_self _ _))).trans (jo x (fun j hj => hx _ (mem_insert_of_mem hj)))
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨S,ke,kp,ks⟩
        obtain ⟨T,te,tp,ts⟩ := jt j hj
        refine ⟨T,te,tp,fun x => ?_⟩
        rw [ko _ (Set.disjoint_right.mp (hdis (show i ≠ j from fun he =>
          hu (he.symm ▸ hj))) ⟨x,rfl⟩)]
        exact ts x
  obtain ⟨K,hk,kg,ka,kd,kw,ko,kt⟩ := aux univ
  choose T ht using fun i => kt i (mem_univ i)
  exact ⟨K,T,hk,kg,ka,kd,kw,fun x hx =>
    ko x (fun i _ he => hx (Set.mem_iUnion.mpr ⟨i,he⟩)),ht⟩

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstFinal -/
section

/-!
# The forest for a mixture of levels

The ordinary blocks are indexed by I. In a first-level module j
the entire core Y j is covered by paths whose tips belong to R j.
The roots in R j are themselves the final tips. In particular there
is no need to identify an extra tip for a root in that module.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Strands Assembly Sequence
open scoped Classical

universe u

variable {V I J : Type u} [Fintype V] [Fintype I] [Fintype J] {W : I → Type u}
    [∀ i, Fintype (W i)] {G : SimpleGraph V} {Z : Set V} {Q : Set (SwitchPath G)}
    {e : ∀ i, W i ↪ V} {A B C : ∀ i, Set (W i)}
    {rel : ∀ i, C i → C i → Prop}

theorem mixed (Y R : J → Set V)
    (hdis : Pairwise (fun i j ↦ Disjoint (Set.range (e i)) (Set.range (e j))))
    (hs : ∀ i, Set.range (e i) ⊆ Z)
    (hy : ∀ j, Y j ⊆ Z)
    (hr : Disjoint Z (⋃ j, R j))
    (hsep : Pairwise fun i j => Disjoint (Y i ∪ R i) (Y j ∪ R j))
    (hysep : Disjoint (⋃ j, Y j) (⋃ i, Set.range (e i)))
    (hQ : Modules.Cover G (Z \ ((⋃ j, Y j) ∪ ⋃ i, Set.range (e i))) (Access.pairedEnds Q) Q)
    (he : Access.pairedEnds Q ⊆ (⋃ j, Y j) ∪ ⋃ i, Set.range (e i))
    (hf : ∀ i, Disjoint (Access.pairedEnds Q) (e i '' (A i ∪ B i ∪ C i)))
    (hev : ∀ i, Even (Access.pairedEnds Q ∩ Set.range (e i)).ncard)
    (hb : ∀ i, BlockCover G (e i) (A i) (B i) (C i) (rel i))
    (hey : ∀ j, Even (Access.pairedEnds Q ∩ Y j).ncard)
    (her : ∀ j, Even (R j).ncard)
    (ht : ∀ j, Tough (G.induce (R j)) 2)
    (hex : ∀ j, Expands G (Y j) (R j)) :
    ∃ (K : SimpleGraph V) (T : ∀ i, Set (C i)), (∀ p ∈ Q, p.graph ≤ K) ∧
      Original G (Z ∪ ⋃ j, R j) K ∧
      tips K (Z ∪ ⋃ j, R j) = (⋃ i, e i '' (Subtype.val '' T i)) ∪ (⋃ j, R j) ∧
      Disjoint (⋃ i, e i '' (Subtype.val '' T i)) (⋃ j, R j) ∧
      ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ rel i x y := by
  have hzs := Set.iUnion_subset hs
  have hzy := Set.iUnion_subset hy
  obtain ⟨H,hkeep,hg,ha,hl,hw,hout,hi⟩ :=
    start_with_paths hQ (Set.union_subset hzy hzs) he
  obtain ⟨L,T,hl,lg,la,ld,lw,lo,lt⟩ :=
    higher hdis hs hf hev hb hg ha hl hw (fun i x =>
      hi _ (.inr (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)))
  have dis (j) : Disjoint (Y j) (R j) :=
    hr.mono (hy j) (Set.subset_iUnion _ _)
  have empty (j) (x) (hx : x ∈ R j) : L.neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hadj
    exact Set.disjoint_left.mp hr (lw (show L.Adj x y from hadj)) (Set.mem_iUnion.mpr ⟨j,hx⟩)
  have ev (j) : Even (total L (Y j)) := by
    apply even_from_ends (hey j)
    intro x hx
    have hu : x ∈ ⋃ j, Y j := Set.mem_iUnion.mpr ⟨j,hx⟩
    rw [lo _ (Set.disjoint_left.mp hysep hu)]
    exact hi _ (.inl hu)
  obtain ⟨K,lk,kg,ka,kd,ky,kr,ko⟩ := extend_all Y R lg la ld dis hsep empty ev her ht hex
  have high (i) (x : W i) :
      (K.neighborSet (e i x)).ncard + (if x ∈ Subtype.val '' T i then 1 else 0) = 2 := by
    have hx : e i x ∈ ⋃ i, Set.range (e i) := Set.mem_iUnion.mpr ⟨i,x,rfl⟩
    rw [ko _ (not_or.mpr ⟨Set.disjoint_right.mp hysep hx,Set.disjoint_left.mp hr (hzs hx)⟩)]
    exact (lt i).2.2 x
  have deg (v : V) (hv : v ∈ Z ∪ ⋃ j, R j) :
      1 ≤ (K.neighborSet v).ncard ∧ ((K.neighborSet v).ncard ≤ 1 →
        v ∈ (⋃ i, e i '' (Subtype.val '' T i)) ∪ (⋃ j, R j)) := by
    rcases hv with hv | hv
    · by_cases hf : v ∈ ⋃ j, Y j
      · rw [ky _ hf]
        omega
      by_cases hg : v ∈ ⋃ i, Set.range (e i)
      · obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp hg
        have hh := high i x
        split at hh
        · rename_i ht
          exact ⟨by omega,fun _ => .inl (Set.mem_iUnion.mpr ⟨i,x,ht,rfl⟩)⟩
        · omega
      rw [ko _ (not_or.mpr ⟨hf,Set.disjoint_left.mp hr hv⟩),lo _ hg,
        hout _ ⟨hv,not_or.mpr ⟨hf,hg⟩⟩]
      omega
    · exact ⟨(kr _ hv).ge,fun _ => .inr hv⟩
  refine ⟨K,T,fun p hp => ((hkeep p hp).trans hl).trans lk,⟨kg,?_,ka,kd,?_⟩,?_,?_,
    fun i => ⟨(lt i).1,(lt i).2.1⟩⟩
  · intro x y he
    by_cases hm : x ∈ (⋃ j, Y j) ∪ (⋃ j, R j)
    · exact hm.elim (fun h => .inl (hzy h)) Or.inr
    have hh : y ∈ K.neighborSet x := he
    rw [ko _ hm] at hh
    exact .inl (lw hh)
  · intro v hv
    exact (Set.ncard_pos (Set.toFinite _)).mp (deg v hv).1
  · ext v
    refine ⟨fun hv => (deg v hv.1).2 hv.2,?_⟩
    rintro (hv | hv)
    · obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hv
      have hh := high i x
      rw [ite_eq_left hx] at hh
      exact ⟨.inl (hs i ⟨x,rfl⟩),by omega⟩
    · exact ⟨.inr hv,(kr _ hv).le⟩
  · refine hr.mono_left ?_
    intro x hx
    obtain ⟨i,y,_,rfl⟩ := Set.mem_iUnion.mp hx
    exact hs i ⟨y,rfl⟩

end Chvatal.V49.First

end
end

/- Chvatal.V49.FirstLists -/
section

/-!
# First-level stars from the two families of lists

Within each family the lists are disjoint, but no disjointness
between the two families is used. Combining their two bounds gives
the Hall condition for the prescribed number of leaves.
-/

noncomputable section

namespace Chvatal.V49.First

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B R W X : Set V} {p a b : ℕ}

structure Part (G : SimpleGraph V) (A W : Set V) (L : V → Set V) (a b : ℕ) : Prop where
  adj : ∀ x ∈ A, L x ⊆ G.neighborSet x
  disjoint : A.Pairwise fun x y => Disjoint (L x) (L y)
  long : ∀ x ∈ A, b * leaves ≤ a * (L x).ncard
  retained : ∀ x ∈ A, 3 * (L x).ncard ≤ 10 * (L x ∩ W).ncard

theorem Part.bound {L : V → Set V} (h : Part G A W L a b) (X : Set V) :
    3 * b * leaves * (X ∩ A).ncard ≤ 10 * a * (W ∩ neighbors G X).ncard := by
  let T (v : ↥(X ∩ A)) := L v.val ∩ W
  have hd : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    exact (h.disjoint i.property.2 j.property.2 (fun he => hij (Subtype.ext he))).mono
      Set.inter_subset_left Set.inter_subset_left
  have hs : (⋃ i, T i) ⊆ W ∩ neighbors G X := by
    intro y hy
    obtain ⟨i,hi,hw⟩ := Set.mem_iUnion.mp hy
    exact ⟨hw,i.val,i.property.1,h.adj _ i.property.2 hi⟩
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Set.ncard_le_ncard hs))
  rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd,
    finsum_eq_sum_of_fintype,mul_sum]
  have hb (i : ↥(X ∩ A)) : 3 * b * leaves ≤ 10 * a * (T i).ncard := by
    have hh := Nat.mul_le_mul_left a (h.retained i.val i.property.2)
    unfold T
    linarith only [h.long i.val i.property.2,hh]
  have hh := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hh
  exact hh

/-- The lists in the first family have length at least 3.8Λ.
The lists in the second have length at least 28Λ. -/
theorem lists {L M : V → Set V} (h : R ⊆ A ∪ B)
    (h₁ : Part G A W L 5 19) (h₂ : Part G B W M 1 28)
    (hx : X ⊆ R) : leaves * X.ncard ≤ (W ∩ neighbors G X).ncard := by
  have hs : X ⊆ (X ∩ A) ∪ (X ∩ B) := by
    intro x h'
    exact (h (hx h')).elim (fun ha => .inl ⟨h',ha⟩) (fun hb => .inr ⟨h',hb⟩)
  have hc := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  linarith only [Nat.mul_le_mul_left leaves hc,h₁.bound X,h₂.bound X,
    Nat.zero_le (W ∩ neighbors G X).ncard]

/-- At depth one all assigned children are leaves, and the root
itself is not a leaf when it has at least two children. -/
theorem star_leaves (T : Cells.Branching G R R W p) (hp : 2 ≤ p) (r : R) :
    (T.tree r 1).leaves = Set.range (fun i => T.child (r,i)) := by
  have start : T.Reach r 0 r.val := rfl
  have step (i : Fin p) : T.Step r.val (T.child (r,i)) := ⟨(r,i),rfl,rfl⟩
  have reach (i : Fin p) : T.Reach r 1 (T.child (r,i)) := ⟨_,start,step i⟩
  have sub : Set.range (fun i => T.child (r,i)) ⊆ (T.tree r 1).tree.neighborSet r.val := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(T.rooted r 1).1,T.mem_vertices.mpr ⟨1,le_rfl,reach i⟩,
      (T.step_adj (step i)).ne,.inr (T.parent_eq start (step i))⟩
  have size := Set.ncard_le_ncard sub
  have inj : Function.Injective (fun i => T.child (r,i)) :=
    fun _ _ he => (Prod.mk.inj (T.child.injective he)).2
  rw [Set.ncard_range_of_injective inj, Nat.card_fin] at size
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n,hn,hs⟩ := T.mem_vertices.mp hx.1
    have hh := hx.2
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · rw [show x = r.val from hs] at hh
      omega
    · obtain ⟨y,hy,⟨q,i⟩,h,rfl⟩ := hs
      have he : q = r := Subtype.ext (h.trans hy)
      exact ⟨i,by rw [he]⟩
  · rintro _ ⟨i,rfl⟩
    exact T.last_leaf (reach i)

theorem stars_of_lists {L M : V → Set V} (hr : R ⊆ A ∪ B) (hd : Disjoint R W)
    (h₁ : Part G A W L 5 19) (h₂ : Part G B W M 1 28) :
    ∃ T : R → Access.Rooted G,
      (∀ r, (T r).root.val = r.val) ∧
      (Pairwise fun r q => Disjoint (T r).tree.verts (T q).tree.verts) ∧
      (∀ r, (T r).tree.verts ⊆ insert r.val W) ∧
      ∀ r, (T r).leaves ⊆ W ∧ (T r).leaves.ncard = leaves := by
  have hh (X : Set R) :
      Nat.card (Fin leaves) * X.ncard ≤ (W ∩ neighbors G (Subtype.val '' X)).ncard := by
    have he := lists hr h₁ h₂ (X := Subtype.val '' X) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_fin leaves] at he
  obtain ⟨f,hf⟩ := assign G Subtype.val W (Fin leaves) hh
  let T : Cells.Branching G R R W leaves :=
    ⟨f.trans (Function.Embedding.subtype W),fun u => (f u).property,hf,hd⟩
  refine ⟨fun r => T.tree r 1,fun _ => rfl,T.apart _,fun _ => T.contained _ _,?_⟩
  intro r
  rw [star_leaves T (by norm_num [leaves]) r]
  constructor
  · rintro _ ⟨i,rfl⟩
    exact T.target _
  · have inj : Function.Injective (fun i => T.child (r,i)) :=
      fun _ _ he => (Prod.mk.inj (T.child.injective he)).2
    rw [Set.ncard_range_of_injective inj,Nat.card_fin]

end Chvatal.V49.First

end
end

/- Chvatal.V49.Preserve.Mixed -/
section

/-!
# Joining levels with different kinds of roots

The graph K contains the path cover and the direct attachments to
first-level roots Q. Its remaining ends T are contacts in the higher
levels. H consists of the higher-level links to the roots O. The
resulting cycle contains every edge of H and K simultaneously.
-/

namespace Chvatal.Strands.Links

open SimpleGraph
open scoped Classical

variable {V I : Type*} [Finite V] {G H K : SimpleGraph V} {U O T R E Q : Set V} {r : I → V}

lemma join_mixed (h : Links G U O T H) (p : Original G R K)
    (ends : tips K R = T ∪ Q) (apart : Disjoint T Q) (sep : Disjoint U R) :
    Leads G (U ∪ R) (O ∪ Q) ∅ (H ⊔ K) := by
  have hd {x y} (e : H.Adj x y) : ¬K.Adj x y := by
    intro a
    exact h.no_edge ((h.support e).resolve_left (Set.disjoint_right.mp sep (p.support _ _ a)))
      ((h.support e.symm).resolve_left (Set.disjoint_right.mp sep (p.support _ _ a.symm))) e
  have sub : T ∪ Q ⊆ R := ends ▸ (show tips K R ⊆ R from fun _ hv ↦ hv.1)
  refine ⟨sup_le h.sub p.sub, ?_, ?_⟩
  · intro x
    rw [disjoint_degree hd]
    have h₁ := h.degree x
    have h₂ := p.degree x
    rw [ends] at h₂
    by_cases hq : x ∈ Q
    · have ht := Set.disjoint_right.mp apart hq
      have hr := sub (.inr hq)
      have hu := Set.disjoint_right.mp sep hr
      have ho : x ∉ O := fun hx ↦ hu (h.old hx)
      simp only [Set.mem_union, ht, hq, hr, hu, ho, or_true, or_false, ite_true,
        Set.notMem_empty, ite_false] at h₁ h₂ ⊢
      omega
    by_cases ht : x ∈ T
    · have hr := sub (.inl ht)
      have hu := Set.disjoint_right.mp sep hr
      simp only [Set.mem_union, ht, hr, hu, hq, or_true, or_false, ite_true,
        Set.notMem_empty, ite_false] at h₁ h₂ ⊢
      omega
    by_cases hr : x ∈ R
    · have hu := Set.disjoint_right.mp sep hr
      simp only [Set.mem_union, ht, hr, hu, hq, or_true, or_false, ite_true,
        Set.notMem_empty, ite_false] at h₁ h₂ ⊢
      omega
    simp only [Set.mem_union, ht, hr, hq, or_false, Set.notMem_empty, ite_false] at h₁ h₂ ⊢
    omega
  · rintro x (hx | hx)
    · obtain ⟨y, hy, hr⟩ := h.reaches x (.inl hx)
      exact ⟨y, .inl hy, hr.mono le_sup_left⟩
    · obtain ⟨u, hu⟩ := p.positive x hx
      obtain ⟨v, hv, hr⟩ := p.linear.reaches_tip p.acyclic (show K.Adj x u from hu)
      rw [p.odd, ends] at hv
      rcases hv with ht | hq
      · obtain ⟨y, hy, hy'⟩ := h.reaches v (.inr ht)
        exact ⟨y, .inl hy, (hr.mono le_sup_right).trans (hy'.mono le_sup_left)⟩
      · exact ⟨v, .inr hq, hr.mono le_sup_right⟩

theorem preserving_mixed [DecidableEq V] (h : Links G U O T H) (M : Access.Prepared G r E)
    (p : Original G R K) (ends : tips K R = T ∪ Q) (apart : Disjoint T Q) (sep : Disjoint U R)
    (roots : Set.range r = O ∪ Q) (remaining : M.remaining = (U ∪ R) \ (O ∪ Q)) :
    ∃ v, ∃ q : G.Walk v v, q.IsHamiltonianCycle ∧ H ⊔ K ≤ q.toSubgraph.spanningCoe := by
  obtain ⟨L, hl, sub, hfill⟩ := (h.join_mixed p ends apart sep).pairs_preserving
  have full : M.Completion L :=
    ⟨roots.symm ▸ hl, fun x ↦ by rw [remaining]; exact hfill x⟩
  obtain ⟨v, q, hq, incl, _⟩ := full.preserving_cycle
  refine ⟨v, q, hq, ?_⟩
  intro x y he
  obtain ⟨a, ha, edge⟩ := sub he
  exact incl a ha edge

theorem through_mixed [DecidableEq V] (h : Links G U O T H) (M : Access.Prepared G r E)
    (p : Original G R K) (ends : tips K R = T ∪ Q) (apart : Disjoint T Q) (sep : Disjoint U R)
    (roots : Set.range r = O ∪ Q) (remaining : M.remaining = (U ∪ R) \ (O ∪ Q))
    {x y : V} (he : K.Adj x y) : V49.Through G x y := by
  obtain ⟨v, q, hq, sub⟩ := h.preserving_mixed M p ends apart sep roots remaining
  exact ⟨v, q, hq, Walk.adj_toSubgraph_iff_mem_edges.mp (sub (.inr he))⟩

end Chvatal.Strands.Links

end
