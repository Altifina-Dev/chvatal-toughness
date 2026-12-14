import Chvatal.Cells.Offers
import Chvatal.Cells.AccessBuilder
import Chvatal.Cells.Conflicts
import Chvatal.Cells.Universal

/-!
# Matching the new ends in one module

The inputs from activation are the possible positions, the strands
touched by each activation and their incidence bounds. The choice of
second positions works for any even set of compatible contacts, after
the private trees and the conflict relation have been fixed.
-/

noncomputable section

namespace Chvatal.Cells

open Filter Function SimpleGraph
open scoped Classical

variable {V X S E : Type*} [Fintype V] {F J : SimpleGraph V} {R P Z U : Set V}
    {d k m s f q t : ℕ} {c γ : ℝ}

def copies (k : ℕ) := 240000 * k

def Quota (F : SimpleGraph V) (f k : ℕ) (D : Set V) : Prop :=
  ∀ x, fraction k * f ≤ ((D ∩ F.neighborSet x).ncard : ℝ) ∧
    ((D ∩ F.neighborSet x).ncard : ℝ) ≤ 4 * (f : ℝ) / k

structure ModuleData (F J : SimpleGraph V) (R P Z : Set V) (d k s f q : ℕ)
    (γ c : ℝ) : Prop where
  sub : F ≤ J
  degree : ∀ x, (F.neighborSet x).ncard = f
  disjoint : Disjoint R Z
  private_set : Disjoint (R ∪ Z) P
  marks : Quota F f k R
  targets : Quota F f k P
  connectors : ∃ W : Fin (10 ^ 7 * d) → Set V, Pairwise (Disjoint on W) ∧
    Z = ⋃ i, W i ∧ ∀ i, Quota F f k (W i)
  sparse : Universal J f (s ^ 100) γ
  power : Power (J.induce R) (1 / 4) c
  expansion : ∀ I : Set R, (J.induce R).IsIndepSet I →
    q * I.ncard ≤ (neighbors (J.induce R) I).ncard

def Collected (J : SimpleGraph V) (R P Z : Set V) (m : ℕ)
    {a l : ℕ} (A : Positions U X S s a l) (pos : E → X) : Prop :=
  ∃ Q : Set V, Even Q.ncard ∧ Q ⊆ R ∪ Z ∧ PrivateTrees J Q P ((s : ℝ) ^ (0.00000001 : ℝ)) ∧
    A.Compatible J Q pos ⌊(m : ℝ) ^ (0.0001 : ℝ)⌋₊

omit [Fintype V] in
theorem Quota.copies_bound (h : Quota F f k R) (hk : 0 < k) (v : V) :
    f ≤ (R ∩ F.neighborSet v).ncard * copies k := by
  have hh := (h v).1
  unfold fraction at hh
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hh
  unfold copies
  exact_mod_cast hh

omit [Fintype V] in
theorem Positions.Compatible.mono {a l b b' : ℕ} {A : Positions U X S s a l}
    {pos : E → X} {Q : Set V} (h : A.Compatible J Q pos b) (hb : b ≤ b') :
    A.Compatible J Q pos b' := by
  obtain ⟨C, hr, hs, hc, hh⟩ := h
  exact ⟨C, hr, hs, fun v => (hc v).trans hb, hh⟩

private theorem scale_gap (hd : d + 1 ≤ s) : (d + 1) * s ^ 10 ≤ s ^ 100 := by
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by omega) (by decide)

theorem ModuleData.links (D : ModuleData F J R P Z d k s f q γ c)
    (hd : 1 < d) (he : 2 ≤ (d : ℝ) ^ (0.00001 : ℝ)) (hg : 0 ≤ γ)
    (hg' : γ ≤ densityLimit d k) (hf : 2 ≤ fraction k * f) (hs : d + 1 ≤ s) :
    ∃ L : Links F R Z d,
      (∀ v, (L.incident v).card ≤ D₀ d) ∧
      (∀ X : Finset R, X.card ≤ s ^ 10 →
        ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card) := by
  obtain ⟨W, hw, hz, hW⟩ := D.connectors
  obtain ⟨L, hl, hh⟩ := Cells.links hd.le he hg hg' hf (scale_gap hs) D.disjoint W hw hz
    (fun z _ => D.marks z) (fun x _ i => hW i x)
    (D.sparse F D.sub (fun x => (D.degree x).le))
  exact ⟨L, fun v => (hl v).2, hh⟩

/-- All thresholds are independent of the order of the module and the
number of contacts, with the order threshold in particular independent
of both f and q. -/
theorem collector :
    ∀ᶠ d : ℕ in atTop, ∀ {k : ℕ}, 0 < k →
    ∃ γ₀ Q : ℝ, 0 < γ₀ ∧ 4 ≤ Q ∧ ∀ {t : ℕ}, 1 < t → ∀ {c : ℝ}, 0 < c →
    ∀ᶠ m : ℕ in atTop, ∀ {f q : ℕ} {γ : ℝ}, 0 ≤ γ → γ ≤ γ₀ →
    2 ≤ fraction k * f → Q * f ≤ q →
    ∀ {V X S E : Type*} [Fintype V] [Nonempty V] [Fintype X] [Finite S] [Finite E]
      {F J : SimpleGraph V} {R P Z U : Set V},
    ModuleData F J R P Z d k (moduleScale m) f q γ c →
    ∀ (A : Positions U X S (moduleScale m) (touches t (moduleScale m)) (strandOrder m)) (pos : E → X),
    (∀ i, Disjoint (A.strands i) (R ∪ Z)) →
    (∀ u, ({v | pos v = u}.ncard : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ)) →
    Collected J R P Z m A pos := by
  obtain ⟨d₀, hd₀⟩ := link_scales
  filter_upwards [eventually_ge_atTop d₀, eventually_ge_atTop 2] with d hd' hd
  intro k hk
  obtain ⟨_, hD, he⟩ := hd₀ d hd'
  obtain ⟨Q, hQ, hlabel⟩ := Links.label_system hd hD
  have hβ : 0 < fraction k := by unfold fraction; positivity
  obtain ⟨g, hg, γ₁, hγ₁, hready⟩ := (private_access hβ).exists
  let γ₀ := min (min (densityLimit d k) γ₁) (1 / 4)
  have hγ₀ : 0 < γ₀ := lt_min (lt_min (densityLimit_pos (by omega) hk) hγ₁) (by norm_num)
  have hboth : γ₀ ≤ min (densityLimit d k) γ₁ := min_le_left _ _
  have hmark : γ₀ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hlinks, hpriv⟩ := le_min_iff.mp hboth
  refine ⟨γ₀, Q, hγ₀, hQ, ?_⟩
  intro t ht c hc
  filter_upwards [moduleScale_top.eventually (eventually_ge_atTop (d + 1)),
    moduleScale_top.eventually (eventually_ge_atTop (10 * D₀ d * copies k)),
    moduleScale_top.eventually (hlabel hg hc (copies k)),
    moduleScale_top.eventually (hready γ₀ hpriv), conflicts_bound d (copies k) ht]
    with m hs hlarge hall hbuild hconf
  intro f q γ hγ hγ' hf hq V X S E _ _ _ _ _ F J R P Z U D A pos hout hpos
  have hf' : 0 < f := Nat.cast_pos.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hf) hβ.le)
  have hdeg := fun x => (D.degree x).le
  have hsp := D.sparse F D.sub hdeg
  obtain ⟨M, hM⟩ := hbuild (J := J) P f D.sub hf' hdeg (fun v => (D.targets v).1)
    (fun Y hY => (hsp Y hY).trans (by gcongr))
  obtain ⟨L, hl, hsmall⟩ := D.links hd he hγ (hγ'.trans hlinks) hf hs
  have hn := (mul_pos hβ (Nat.cast_pos.mpr hf')).trans_le (D.marks (Classical.arbitrary V)).1
  obtain ⟨x, hx, _⟩ := Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hn).ne'
  let _ : Nonempty R := ⟨⟨x, hx⟩⟩
  obtain ⟨B, hB⟩ := hall (X := X) M L (J.induce R) f q D.disjoint D.sub le_rfl hf' hq
    hM.1 hl hsmall D.power D.expansion (D.sparse.marks (hγ'.trans hmark) R)
  have hD₀ : 0 < D₀ d := Nat.mul_pos (by decide : 0 < 10 ^ 16) (by omega : 0 < d)
  have hs₀ : 0 < moduleScale m := by omega
  have hK : 0 < copies k := by unfold copies; positivity
  obtain ⟨Q', hQ', hsub, hball, hmatch⟩ := B.offers A pos (fun u => Nat.le_floor (hpos u))
    hout hB D.sub hf' (fun y _ => hdeg y) (fun y _ => D.marks.copies_bound hk y)
    (by positivity) hlarge
  exact ⟨Q', hQ', hsub, hM.2 _ (D.private_set.mono_left hsub) hball,
    hmatch.mono (Nat.le_floor hconf)⟩

end Chvatal.Cells
