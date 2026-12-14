import Chvatal.Modules.Cover

/-!
# Modules, cores and paths between them (Section 5)

Theorem `construction` chooses an absolute tree-neighborhood
constant and the remaining parameters in order. Its output
`Construction` includes the sparse levels, the mixed choices,
the reserved trees and the path-cover guarantee for every
admissible remainder. The final lemmas read off the degree,
expansion, and disjointness properties from those choices.

## Thresholds for the levels

The powers appearing in the universal sparsity bound fit
below the preceding patch threshold. The first level uses
the square root bound instead. The last index is the least
positive level whose patch threshold reaches the host order.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

def height (f i : ℕ) := f ^ (8 * 1000 ^ (i-1))

def width (f C i : ℕ) :=
  ⌊(f:ℝ) ^ (((1000:ℝ)^(i-1))/(1000 * (C:ℝ)))⌋₊

def beta (k : ℕ) : ℝ := 1 / (240000 * (k:ℝ))

variable {f C i k m b n : ℕ} {γ : ℝ}

lemma width_pow (f : ℕ) (hC : 2 ≤ C) (i : ℕ) :
    ((width f C i ^ C : ℕ) : ℝ) ≤ (f:ℝ) ^ (((1000:ℝ)^(i-1))/1000) := by
  have hc : (0:ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have he : (((1000:ℝ)^(i-1))/(1000 * (C:ℝ))) * C = ((1000:ℝ)^(i-1))/1000 := by
    field_simp
  rw [Nat.cast_pow,← he,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _

lemma first_width (hf : 2 ≤ f) (hC : 2 ≤ C) (hg : 0 < γ) (hl : 1 ≤ γ^2 * f) :
    ((width f C 1 ^ C : ℕ) : ℝ) ≤ γ * f := by
  apply (width_pow f hC 1).trans
  have h₁ : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  refine (Real.rpow_le_rpow_of_exponent_le h₁ (show
    ((1000:ℝ)^(1-1))/1000 ≤ 1/2 by norm_num)).trans ?_
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg f)]⟩

lemma width_le (hf : 2 ≤ f) (hC : 2 ≤ C) (hi : 2 ≤ i) :
    width f C i ^ C ≤ height f (i-1) := by
  have h₁ : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  apply (Nat.cast_le (α := ℝ)).mp
  refine (width_pow f hC i).trans ?_
  unfold height
  rw [Nat.cast_pow,← Real.rpow_natCast (f:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le h₁
  rw [show i - 1 = i - 2 + 1 by omega,pow_succ,Nat.add_sub_cancel]
  push_cast
  linarith [show (0:ℝ) ≤ 1000^(i-2) by positivity]

lemma level_exists (hf : 2 ≤ f) (n : ℕ) : ∃ i, 1 ≤ i ∧ n ≤ height f i := by
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  have hh : n ≤ 8 * 1000^n :=
    (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 1000) n).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  unfold height
  rw [Nat.add_sub_cancel]
  exact (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left hf n).trans
    (Nat.pow_le_pow_right (by omega) hh))

def lastLevel (hf : 2 ≤ f) (n : ℕ) := Nat.find (level_exists hf n)

lemma level_spec (hf : 2 ≤ f) (n : ℕ) :
    1 ≤ lastLevel hf n ∧ n ≤ height f (lastLevel hf n) :=
  Nat.find_spec (level_exists hf n)

lemma level_min (hf : 2 ≤ f) (hi : 1 ≤ i) (hn : n ≤ height f i) :
    lastLevel hf n ≤ i := Nat.find_min' (level_exists hf n) ⟨hi,hn⟩

end

end Chvatal.Modules

/-!
# Choosing the factor degree

The lower bounds are expressed before the host order is
known. The ceiling in the list length costs at most a factor
of two. A quadratic bound suffices for each incidence test.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {f m b k : ℕ} {γ : ℝ}

lemma fourth_budget (hf : 3 * 8000^2 ≤ f) :
    f + 1 + f ≤ (f / 4000)^4 ∧ f + 1 + f ≤ (f / 2000)^4 := by
  let a := f / 4000
  have ha : f ≤ 8000 * a := by unfold a; omega
  have hb : 3 * 8000 ≤ a := by unfold a; omega
  have hc := Nat.mul_le_mul_right a hb
  have hd : f + 1 + f ≤ a^2 := by rw [pow_two]; omega
  have he := hd.trans (Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 2 ≤ 4))
  exact ⟨he,he.trans (Nat.pow_le_pow_left (by unfold a; omega : a ≤ f / 2000) _)⟩

lemma rounded_length (hm : 1 ≤ m) (hg : 0 < γ) (hl : (m:ℝ) ≤ γ * f)
    (hu : 8000 * m * γ ≤ 1) (ha : 6 ≤ γ^2 * f) (hb : b = ⌈γ * f⌉₊) :
    m ≤ b ∧ 4*b ≤ f ∧ 4000*b*m ≤ f ∧ 4*f+1+f ≤ b^4 ∧ 6*f ≤ b^4 := by
  have hh : γ * f ≤ b := by rw [hb]; exact Nat.le_ceil _
  have hmb : m ≤ b := Nat.cast_le.mp (hl.trans hh)
  have hc : (b:ℝ) ≤ 2 * γ * f := by
    have hh' : (b:ℝ) < γ * f + 1 := by rw [hb]; exact Nat.ceil_lt_add_one (by positivity)
    have h₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h₁ : 4000 * (b:ℝ) * m ≤ f := by
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg f)]
  have h₂ : 4000*b*m ≤ f := by exact_mod_cast h₁
  have h₃ : (6:ℝ) * f ≤ (b:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg f),
      pow_le_pow_left₀ (by positivity) hh 2]
  have h₄ : 6 * f ≤ b ^ 2 := by exact_mod_cast h₃
  have h₅ := h₄.trans (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4))
  have := Nat.le_mul_of_pos_right (4000*b) hm
  exact ⟨hmb,by omega,h₂,by omega,h₅⟩

lemma gamma_cut (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ beta k / 1000 ∧
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → 8000 * (m:ℝ) * γ ≤ 1 := by
  let d : ℝ := 8000 * m
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < beta k := by unfold beta; positivity
  refine ⟨min (beta k / 1000) (1/d),lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
  intro γ _ h
  have hh := (le_div_iff₀ hd).mp (h.le.trans (min_le_right _ _))
  rwa [mul_comm] at hh

lemma factor_threshold (hg : 0 < γ) (m ℓ a : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → 2 ≤ f ∧ 3*8000^2 ≤ f ∧
      ℓ ≤ f/4000 ∧ (m:ℝ) ≤ γ*f ∧ 6 ≤ γ^2*f ∧ (a:ℝ) ≤ p*f/4 := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((m:ℝ)/γ)
  obtain ⟨c,hc⟩ := exists_nat_gt (6 / γ^2)
  obtain ⟨d,hd⟩ := exists_nat_gt (4*(a:ℝ)/p)
  rw [div_lt_iff₀ hg] at hb
  rw [div_lt_iff₀ (by positivity)] at hc
  rw [div_lt_iff₀ hp] at hd
  refine ⟨3*8000^2 + 4000*ℓ + b + c + d,?_⟩
  intro f hf
  have hb' : (b:ℝ) ≤ f := by exact_mod_cast (show b ≤ f by omega)
  have hc' : (c:ℝ) ≤ f := by exact_mod_cast (show c ≤ f by omega)
  have hd' : (d:ℝ) ≤ f := by exact_mod_cast (show d ≤ f by omega)
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · linarith only [hb,mul_le_mul_of_nonneg_right hb' hg.le]
  · linarith only [hc,mul_le_mul_of_nonneg_right hc' (sq_nonneg γ)]
  · linarith only [hd,mul_le_mul_of_nonneg_right hd' hp.le]

end

end Chvatal.Modules

/-!
# The data of the module construction

The small colors are indexed by nine named classes and the
connector classes. The two large colors and the extra class
for representatives are grouped with the available part of
the module draws to form the protected set.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

abbrev Small (d : ℕ) := Fin 9 ⊕ Fin (10^7*d)

def small {d : ℕ} (i : Small d) : Color d := .inl i

def named {d : ℕ} (i : Fin 9) : Color d := small (.inl i)

def connector {d : ℕ} (i : Fin (10^7*d)) : Color d := small (.inr i)

def side {d : ℕ} (b : Bool) : Color d := .inr b

def allowedColors (d : ℕ) : Set (Color d) :=
  {z | z ≠ named 8 ∧ z ≠ side false ∧ z ≠ side true}

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t q f l : ℕ} {γ ξ c : ℝ} {H : ℕ → ℕ} {r : Plan.{u}}

namespace Layout

variable (L : Layout G H l r)

def protectedColors (Z : Color d → Finset V) :=
  L.protectedSet (Z (side false)) (Z (side true)) (Z (named 8))

def marks := L.removed \ L.safe

def inModule (i : ↥L.modules) (D : Finset V) :=
  univ.filter (fun x : Vertices L.modules i ↦ x.val ∈ D)

lemma mem_marks (i : ↥L.modules) (x : Vertices L.modules i) :
    x.val ∈ L.marks ↔ x ∈ L.moduleMarks i := by
  constructor
  · intro hx
    obtain ⟨hr,hs⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hr
    have hh : z = inc (Vertices L.modules) i x := (place L.packed.disjoint).injective he
    have h : x ∈ L.modulePlus i := mem_part.mpr (hh ▸ hz)
    by_contra hn
    exact hs (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_sdiff.mpr ⟨h,hn⟩)⟩)
  · intro hx
    have h : x ∈ L.modulePlus i := by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact u.property
    refine mem_sdiff.mpr ⟨L.mem_removed i x h,?_⟩
    intro hs
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hs
    obtain ⟨y,hy,he⟩ := mem_image.mp hj
    have hh : inc (Vertices L.modules) j y = inc (Vertices L.modules) i x :=
      (place L.packed.disjoint).injective he
    have hij := congrArg Sigma.fst hh
    change j = i at hij
    subst j
    have hxy := (inc (Vertices L.modules) i).injective hh
    exact (mem_sdiff.mp hy).2 (hxy.symm ▸ hx)

lemma in_marks (i : ↥L.modules) : L.inModule i L.marks = L.moduleMarks i := by
  ext x
  simp [inModule,L.mem_marks]

lemma in_color (i : ↥L.modules) (D : Finset V) : L.inModule i D = L.localColor D i := by
  ext x
  simp only [inModule,mem_filter,mem_univ,true_and,localColor,mem_part]
  rfl

end Layout

structure Construction (G : SimpleGraph V) (d k C t f q : ℕ) (γ ξ c : ℝ) where
  factorSize : 2 ≤ f
  colorsLarge : 2 * (9 + 10^7*d) ≤ k
  scale : Plan.{u}
  degree : scale.f = f
  length : scale.b = ⌈γ * f⌉₊
  prob : scale.p = 1 / (4 * k)
  powerConstant : scale.c₂ = c
  expansion : scale.q = q
  layout : Layout G (height f) (lastLevel factorSize (Nat.card V)) scale
  nonempty : layout.modules.Nonempty
  sparse : ∀ i : ↥layout.modules, ∃ j, 1 ≤ j ∧ j ≤ lastLevel factorSize (Nat.card V) ∧
    (∀ x ∈ i.val, layout.levels.level x = j) ∧ Sparse G i.val.toFinset f (width f C j ^ C) (γ * f)
  colors : Color d → Finset V
  shades : layout.Shades (weight d k) colors t
  trees : Access.Reserved G (↑layout.E : Set V) (Fin 411)
  paths : layout.HasPaths (layout.protectedColors colors) trees
  treeDegree : ∀ i x, ξ * f ≤ ((layout.factor.neighborSet x ∩ trees.targets i).ncard : ℝ)

end

end Chvatal.Modules

/-!
# Existence of all the data in Section 5

The constant for the tree neighborhoods is absolute. The
constant in the power estimate is chosen using only k.
All remaining scales are chosen before the host graph and
its order are specified.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t q f l : ℕ} {γ ξ c : ℝ} {H : ℕ → ℕ} {r : Plan.{u}}

lemma module_sparse (hf : 2 ≤ f) (hC : 2 ≤ C) (hg : 0 < γ) (ha : 1 ≤ γ^2*f)
    (hd : r.f = f) (hb : r.b = ⌈γ*f⌉₊) (L : Layout G (height f) l r)
    (i : ↥L.modules) : ∃ j, 1 ≤ j ∧ j ≤ l ∧
      (∀ x ∈ i.val, L.levels.level x = j) ∧ Sparse G i.val.toFinset f (width f C j ^ C) (γ * f) := by
  obtain ⟨j,hj,hj',hs⟩ := (L.packed.good _ i.property).2.2.2.2
  have hc := L.closed
  rw [hd] at hc
  exact ⟨j,hj,hj',hs,Levels.sparse (M := fun a ↦ width f C a ^ C) hc hb
    (first_width hf hC hg ha) (fun _ hi _ ↦ width_le hf hC hi) j hj hj'
    (fun x hx ↦ hs x (Set.mem_toFinset.mp hx))⟩

theorem construction :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ k : ℕ, 18 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∀ d C t : ℕ, 2 * (9 + 10^7*d) ≤ k → 2 ≤ C →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ beta k / 1000 ∧
    ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → Even f →
    ∀ q : ℕ, ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ a : ℕ, t₀ ≤ a →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Tough G a → 2*a+1 ≤ Nat.card V → Nonempty (Construction G d k C t f q γ ξ c) := by
  obtain ⟨n,Q',s,ℓ,ha,hs,hℓ⟩ := tree_constants.{u}
  have hn := base_pos n
  refine ⟨base n / 8000,by positivity,?_⟩
  intro k hk
  let p : ℝ := 1 / (4 * k)
  have hk' : (18:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by unfold p; positivity
  have hp' : 5*p ≤ 1/2 := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  let e := max ℓ 40
  obtain ⟨m,_,hm,c₁,c₂,_,hc,h⟩ := layouts.{u} hp hp' e 1
  refine ⟨c₂,hc,?_⟩
  intro d C t hd hC
  obtain ⟨g,T,hZ⟩ := shade_threshold.{u} hd t
  obtain ⟨γ₀,hγ,hγ',hcut⟩ := gamma_cut (m := m+g) (k := k) (by omega) (by omega)
  refine ⟨γ₀,hγ,hγ',?_⟩
  intro γ hg hg'
  have hu := hcut γ hg hg'
  have hpos : (0:ℝ) < 1/k := by positivity
  obtain ⟨f₀,hf₀⟩ := factor_threshold hg (m+g) ℓ ((n+1)*s) hpos
  refine ⟨f₀,?_⟩
  intro f hf he q
  obtain ⟨hf',hl,hmin,hlo,hhi,hrep⟩ := hf₀ f hf
  let b := ⌈γ*f⌉₊
  obtain ⟨hmb,hbf,hload,hbud,hbud'⟩ := rounded_length (b := b) (by omega) hg hlo hu hhi rfl
  have hload' : 4000*b*m ≤ f := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hload
  obtain ⟨r,hr,t₀,ht,hG⟩ := h f b he (by omega) hbf hload' hbud (fourth_budget hl).2
    q Q' (100*T) 1 ha.pos
  refine ⟨t₀,ht,?_⟩
  intro a ha' V _ _ G htough horder
  have hV : 0 < Fintype.card V := by rw [Nat.card_eq_fintype_card] at horder; omega
  let : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩ := hr
  have hspec := level_spec hf' (Nat.card V)
  obtain ⟨L⟩ := hG a ha' htough horder (height f) (lastLevel hf' (Nat.card V)) hspec.1 hspec.2
  have hne := L.modules_nonempty hspec.1 hspec.2
  let : Nonempty ↥L.modules := hne.to_subtype
  obtain ⟨Z,hz⟩ := hZ (r := r) (by rw [h8]; omega) (by rwa [h8,h9]) h10 L
  obtain ⟨Y,hy⟩ := L.classes (masses n) hℓ (by rw [h5]; exact le_max_left _ _)
    (by rw [h5]; exact le_max_right _ _) (by rwa [h9])
    (by rw [h9]; exact (fourth_budget hl).1) (.inr false) rfl
  have hrep' : (((n+1)*s : ℕ) : ℝ) ≤ weight d k (named 8) * r.f / 4 := by
    rw [h9]
    exact hrep
  obtain ⟨A⟩ := Layout.prepare (b := side false) (c := side true) (d := named 8)
    hz (probabilities hd) rfl rfl (by simp [side]) (by simp [side,named,small])
    (by simp [side,named,small]) hy (by rwa [h7]) hs hrep'
  obtain ⟨D,hP,hF⟩ := A.trees_and_paths
  exact ⟨⟨hf',hd,r,h9,h8,h1,h3,h6,L,hne,module_sparse hf' hC hg (by linarith) h9 h8 L,
    Z,hz,D,hP,by rw [h9] at hF; exact hF⟩⟩

end

end Chvatal.Modules

/-!
# Disjoint regions and the two access colors

Only the eight named colors used separately, the connector
classes, the first set, the marks and the protected set are
counted as regions. Moving a pullback through both inclusions
identifies the mark graph and its expansion in each module.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t q f l : ℕ} {γ ξ c : ℝ} {H : ℕ → ℕ} {r : Plan.{u}}

namespace Layout

variable {L : Layout G H l r} {Z : Color d → Finset V}

lemma shades_outside (h : L.Shades (weight d k) Z t) (i : Color d) :
    Disjoint (Z i) L.E ∧ Disjoint (Z i) L.removed :=
  L.available_disjoint (h.1.1 i)

lemma marks_disjoint (h : L.Shades (weight d k) Z t) :
    Disjoint L.marks (L.protectedColors Z) := by
  have hh (i : Color d) : Disjoint L.marks (Z i) :=
    (shades_outside h i).2.symm.mono_left sdiff_subset
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨hh _,disjoint_union_right.mpr ⟨sdiff_disjoint,hh _⟩⟩,hh _⟩

lemma protected_disjoint (h : L.Shades (weight d k) Z t) :
    Disjoint (L.protectedColors Z) L.E :=
  disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨(shades_outside h _).1,disjoint_union_left.mpr
      ⟨L.removed_E.mono_left L.safe_removed,(shades_outside h _).1⟩⟩,
    (shades_outside h _).1⟩

lemma color_disjoint (h : L.Shades (weight d k) Z t) (i : ↥(allowedColors d)) :
    Disjoint (Z i.val) (L.protectedColors Z) :=
  disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨h.1.2.1 i.property.2.1,disjoint_union_right.mpr
      ⟨(shades_outside h _).2.mono_right L.safe_removed,h.1.2.1 i.property.2.2⟩⟩,
    h.1.2.1 i.property.1⟩

end Layout

inductive Region (d : ℕ) where
  | first
  | marks
  | protectedSet
  | color (i : ↥(allowedColors d))

namespace Construction

variable (D : Construction G d k C t f q γ ξ c)

def region : Region d → Finset V
  | .first => D.layout.E
  | .marks => D.layout.marks
  | .protectedSet => D.layout.protectedColors D.colors
  | .color i => D.colors i.val

lemma regions : Pairwise (fun i j ↦ Disjoint (D.region i) (D.region j)) := by
  intro i j h
  have h₁ : Disjoint D.layout.marks D.layout.E :=
    D.layout.removed_E.mono_left sdiff_subset
  have h₂ := Layout.protected_disjoint D.shades
  have h₃ := Layout.marks_disjoint D.shades
  have h₄ (i) := (Layout.shades_outside D.shades i).1
  have h₅ (i) : Disjoint (D.colors i) D.layout.marks :=
    (Layout.shades_outside D.shades i).2.mono_right sdiff_subset
  have h₆ := Layout.color_disjoint D.shades
  cases i <;> cases j
  · exact (h rfl).elim
  · exact h₁.symm
  · exact h₂.symm
  · exact (h₄ _).symm
  · exact h₁
  · exact (h rfl).elim
  · exact h₃
  · exact (h₅ _).symm
  · exact h₂
  · exact h₃.symm
  · exact (h rfl).elim
  · exact (h₆ _).symm
  · exact h₄ _
  · exact h₅ _
  · exact h₆ _
  · rename_i i j
    exact D.shades.1.2.1 (show i.val ≠ j.val from
      fun e ↦ h (congrArg Region.color (Subtype.ext e)))

include D in
lemma k_positive : 0 < k := by have := D.colorsLarge; omega

include D in
lemma beta_le : beta k ≤ (1 / (k:ℝ)) / 4 := by
  have hk : (0:ℝ) < k := by exact_mod_cast D.k_positive
  unfold beta
  field_simp
  norm_num

lemma small_coverage (W : Finset V) (hw : W ∈ D.layout.original) (i : Small d) :
    beta k * W.card ≤ ((W ∩ D.colors (small i)).card : ℝ) := by
  have hh := (D.shades.bounds (probabilities D.colorsLarge) W
    (Or.inl (Or.inl hw)) (small i)).1
  change (1 / (k:ℝ)) * W.card / 4 ≤ _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_right D.beta_le (Nat.cast_nonneg W.card)]

lemma list_access (x : V) (hx : (D.layout.levels.list x).card = D.scale.b) :
    beta k * D.scale.b ≤ ((D.layout.levels.list x ∩ D.colors (named 7)).card : ℝ) := by
  rw [← hx]
  exact D.small_coverage _ (Or.inl (Or.inr ⟨x,hx.ge,rfl⟩)) (.inl 7)

lemma patch_access {W : Finset V} (hw : W ∈ D.layout.levels.patches)
    (x : V) (hx : x ∈ W) :
    beta k * (offers D.layout.patch W x).card ≤
      ((offers D.layout.patch W x ∩ D.colors (named 6)).card : ℝ) := by
  rw [← D.layout.merged.internal W hw x hx]
  exact D.small_coverage _ (Or.inl (Or.inl
    (Or.inr ⟨x,D.layout.merged.minDegree W hw x hx,rfl⟩))) (.inl 6)

lemma module_degrees (i : ↥D.layout.modules) (x : Vertices D.layout.modules i) (j : Small d) :
    beta k * f ≤ ((offers (D.layout.moduleGraph i)
      (D.layout.inModule i (D.colors (small j))) x).card : ℝ) ∧
    ((offers (D.layout.moduleGraph i)
      (D.layout.inModule i (D.colors (small j))) x).card : ℝ) ≤ 4 * f / k := by
  rw [D.layout.in_color]
  have hh := D.shades.modules (probabilities D.colorsLarge) (small j) i x
  rw [D.degree] at hh
  change (1 / (k:ℝ)) * f / 4 ≤ ((offers (D.layout.moduleGraph i)
      (D.layout.localColor (D.colors (small j)) i) x).card : ℝ) ∧
    ((offers (D.layout.moduleGraph i) (D.layout.localColor (D.colors (small j)) i) x).card : ℝ)
      ≤ 2 * (1/k) * f at hh
  have hk : (0:ℝ) < k := by exact_mod_cast D.k_positive
  refine ⟨?_,hh.2.trans ?_⟩
  · linarith only [hh.1,mul_le_mul_of_nonneg_right D.beta_le (Nat.cast_nonneg f)]
  · field_simp
    linarith [Nat.cast_nonneg (α := ℝ) f]

lemma mark_degrees (i : ↥D.layout.modules) (x : Vertices D.layout.modules i) :
    beta k * f ≤ ((offers (D.layout.moduleGraph i) (D.layout.inModule i D.layout.marks) x).card : ℝ) ∧
    ((offers (D.layout.moduleGraph i) (D.layout.inModule i D.layout.marks) x).card : ℝ) ≤ 4 * f / k := by
  have hh := (D.layout.inside i).inner.original x
  rw [D.prob,D.degree] at hh
  rw [D.layout.in_marks]
  have hk : (0:ℝ) < k := by exact_mod_cast D.k_positive
  refine ⟨le_trans ?_ hh.1,hh.2.trans ?_⟩
  · unfold beta
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) f]
  · field_simp
    linarith [Nat.cast_nonneg (α := ℝ) f]

lemma core_degrees (i : D.layout.CoreIndex) (x : D.layout.CoreVertex i) (j : Small d) :
    beta k * f ≤ ((offers (D.layout.coreFactor i)
      (part (inc D.layout.CoreVertex i) (part D.layout.coreMap (D.colors (small j)))) x).card : ℝ) := by
  have hh := D.shades.cores (probabilities D.colorsLarge) (small j) i x
  rw [D.degree] at hh
  change (1 / (k:ℝ)) * f / 4 ≤ _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_right D.beta_le (Nat.cast_nonneg f)]

end Construction

end

end Chvatal.Modules

/-!
# Power and expansion in the mark graph

Use the nested induced graph to give the mark vertices their
own type. Its inclusion into the module is injective with image
exactly the marks there. Independent sets in this graph are
tested in the larger first draw inside the module.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t q f l : ℕ} {γ ξ c : ℝ} {H : ℕ → ℕ} {r : Plan.{u}}

omit [Fintype V] in
lemma expands_induced {X : Finset V} (h : Expands G X q) :
    Expands (G.induce (↑X : Set V)) univ q := by
  intro I hi
  let e := inclusion X
  have he : G.IsIndepSet (↑(I.image e) : Set V) := by
    intro x hx y hy hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact hi hx' hy' (fun h ↦ hn (congrArg e h))
  have hh := h _ he
  rw [card_image_of_injective _ e.injective] at hh
  refine hh.trans (le_trans (card_le_card ?_) (card_image_le (f := e)))
  intro x hx
  obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨hx',hadj⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨⟨x,hx'⟩,mem_biUnion.mpr
    ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hadj⟩⟩,rfl⟩

namespace Layout

variable (L : Layout G H l r)

abbrev MarkVertex (i : ↥L.modules) := ↥(↑(L.inside i).marks :
  Set ↥(↑(part (inc (Vertices L.modules) i) L.plusSet) : Set (Vertices L.modules i)))

def markMap (i : ↥L.modules) : L.MarkVertex i ↪ Vertices L.modules i :=
  (inclusion (L.inside i).marks).trans (inclusion (L.modulePlus i))

lemma mark_image (i : ↥L.modules) :
    scope (L.markMap i) = L.inModule i L.marks := by
  rw [L.in_marks]
  ext x
  constructor
  · intro hx
    obtain ⟨u,rfl⟩ := mem_scope.mp hx
    exact mem_image.mpr ⟨u.val,u.property,rfl⟩
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_scope.mpr ⟨⟨u,hu⟩,rfl⟩

def markGraph (i : ↥L.modules) := (G.induce i.val).comap (L.markMap i)

end Layout

namespace Construction

variable (D : Construction G d k C t f q γ ξ c)

lemma mark_power (i : ↥D.layout.modules) : Power (D.layout.markGraph i) (1/4) c := by
  have hh := (D.layout.inside i).power
  rw [D.powerConstant] at hh
  exact hh

lemma mark_expansion (i : ↥D.layout.modules) :
    Expands (D.layout.markGraph i) univ q := by
  have hh := expands_induced (D.layout.inside i).inner.expand
  rw [D.expansion] at hh
  exact hh

lemma core_expansion (i : D.layout.CoreIndex) (j : Small d) :
    Expands (D.layout.coreAt i)
      (part (inc D.layout.CoreVertex i) (part D.layout.coreMap (D.colors (small j)))) t :=
  D.shades.2 _ _

lemma host_factor : D.layout.factor ≤ G ∧ ∀ x, (D.layout.factor.neighborSet x).ncard = f :=
  ⟨D.layout.sub,fun x ↦ (D.layout.degree x).trans D.degree⟩

lemma module_factor (i : ↥D.layout.modules) :
    D.layout.moduleGraph i ≤ G.induce i.val ∧ ∀ x, ((D.layout.moduleGraph i).neighborSet x).ncard = f :=
  ⟨(D.layout.inside i).plus.factor,fun x ↦ ((D.layout.inside i).plus.degree x).trans D.degree⟩

lemma core_factor (i : D.layout.CoreIndex) :
    D.layout.coreFactor i ≤ D.layout.coreAt i ∧ ∀ x, ((D.layout.coreFactor i).neighborSet x).ncard = f :=
  ⟨(D.layout.inside i.1).coreSub i.2,fun x ↦
    ((D.layout.inside i.1).coreRegular i.2 x).trans D.degree⟩

end Construction

end

end Chvatal.Modules

/-!
# Sparsity on an embedded vertex type

The ambient formulation of sparsity also applies to every
graph on the module itself. Lifting its edges leaves all
neighborhood counts within the tested set unchanged.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : SimpleGraph V} {D : Finset V} {δ : ℝ} {m f : ℕ}

omit [Fintype V] [DecidableEq W] in
lemma Sparse.restrict (h : Sparse G D f m δ) (e : W ↪ V)
    (he : ∀ x, e x ∈ D) : Sparse (G.comap e) univ f m δ := by
  intro X _ hx K hk hh
  let F : SimpleGraph V := {
    Adj := fun x y ↦ ∃ a b, e a = x ∧ e b = y ∧ K.Adj a b
    symm := ⟨by
      rintro x y ⟨a,b,rfl,rfl,ha⟩
      exact ⟨b,a,rfl,rfl,ha.symm⟩⟩
    loopless := ⟨by
      rintro x ⟨a,b,rfl,h,hab⟩
      exact hab.ne (e.injective h.symm)⟩ }
  have hf : F ≤ G := by
    rintro x y ⟨a,b,rfl,rfl,ha⟩
    exact hk ha
  have hn (a : W) : offers F (X.image e) (e a) = (offers K X a).image e := by
    let _ : DecidablePred (F.Adj (e a)) := fun _ ↦ Classical.propDecidable _
    ext x
    constructor
    · intro hy
      obtain ⟨hy,⟨v,w,hv,hw,hadj⟩⟩ := mem_filter.mp hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      have h' := e.injective hw
      have h'' := e.injective hv
      subst w
      subst v
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hadj⟩,rfl⟩
    · intro hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨hb,hba⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ hb,a,b,rfl,rfl,hba⟩
  have hs : X.image e ⊆ D := by
    intro x hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact he a
  have hd : ∀ x ∈ X.image e, (offers F (X.image e) x).card ≤ f := by
    intro x hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    rw [hn,card_image_of_injective _ e.injective]
    exact hh a ha
  have hv : volume F (X.image e) = volume K X := by
    unfold volume
    rw [sum_image e.injective.injOn]
    exact sum_congr rfl fun x _ ↦ by rw [hn,card_image_of_injective _ e.injective]
  have hi := h _ hs (card_image_le.trans hx) _ hf hd
  rw [card_image_of_injective _ e.injective] at hi
  rw [volume_edges,volume_edges] at hv
  rwa [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hv]

variable {d k C t q : ℕ} {γ ξ c : ℝ}

lemma Construction.module_sparse (A : Construction G d k C t f q γ ξ c)
    (i : ↥A.layout.modules) :
    ∃ j, 1 ≤ j ∧ j ≤ lastLevel A.factorSize (Nat.card V) ∧
      (∀ x ∈ i.val, A.layout.levels.level x = j) ∧
      Sparse (G.induce i.val) univ f (width f C j ^ C) (γ*f) := by
  obtain ⟨j,hj,hj',hl,hs⟩ := A.sparse i
  exact ⟨j,hj,hj',hl,hs.restrict (⟨Subtype.val,Subtype.val_injective⟩ : ↥i.val ↪ V)
    (fun x ↦ Set.mem_toFinset.mpr x.property)⟩

end

end Chvatal.Modules

/-!
# The union of the connector classes

The first eight named classes are, in order, A, W, A_f,
B_f, C_f, P, S₁ and S₂. The ninth is the representative
class contained in the protected set. The separate connector
classes can also be used together as Z_*.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t q f : ℕ} {γ ξ c : ℝ}

def namedRegion (d : ℕ) (i : Fin 8) : Region d := .color ⟨named i.castSucc,by
  refine ⟨?_,by simp [named,small,side],by simp [named,small,side]⟩
  intro h
  have hh : i.castSucc = 8 := Sum.inl.inj (Sum.inl.inj h)
  have := congrArg Fin.val hh
  change i.val = 8 at this
  omega⟩

def connectorRegion (i : Fin (10^7*d)) : Region d :=
  .color ⟨connector i,by simp [allowedColors,named,small,connector,side]⟩

namespace Construction

variable (A : Construction G d k C t f q γ ξ c)

def connectors := univ.biUnion (fun i : Fin (10^7*d) ↦ A.colors (connector i))

lemma connectors_disjoint {i : Region d} (h : ∀ j, i ≠ connectorRegion (d := d) j) :
    Disjoint (A.region i) A.connectors := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (A.regions (h j)) hx hj

lemma connector_parts : Pairwise (fun i j ↦ Disjoint
    (A.colors (connector i)) (A.colors (connector j))) := by
  intro i j h
  exact A.shades.1.2.1 (show connector i ≠ connector j from
    fun e ↦ h (Sum.inr.inj (Sum.inl.inj e)))

end Construction

end

end Chvatal.Modules

/-!
# Reading a path cover on the remaining set

The paths are recorded in the whole host. Containment in
the remaining vertex set follows from the required internal
set and endpoint set.
-/

namespace Chvatal.Modules

variable {V : Type*} {G : SimpleGraph V} {M E X : Set V}
    {Q : Set (SwitchPath G)} {p : SwitchPath G}

lemma Cover.contained (h : Cover G M E Q) (hm : M ⊆ X) (he : E ⊆ X)
    (hp : p ∈ Q) : p.vertices ⊆ X := by
  intro x hx
  by_cases hn : x ∈ p.ends
  · have hh : x ∈ Access.pairedEnds Q := ⟨p,hp,hn⟩
    rw [h.paired.ends] at hh
    exact he hh
  · exact hm ((h.internal x).mp ⟨p,hp,hx,hn⟩)

end Chvatal.Modules
