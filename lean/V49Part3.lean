import Chvatal.Join.Prepare
import Chvatal.Modules
import Chvatal.Modules.Bank
import Chvatal.Modules.Pack
import Chvatal.Modules.Patches
import Chvatal.Modules.Restrict
import Chvatal.Modules.Selections
import Chvatal.Modules.Slots
import Chvatal.Modules.Sparse
import Chvatal.V49.Modules.Joining
import V49Part1
import V49Part2

/- Chvatal.V49.Join -/
section

/-!
# Adding short paths to the first sample

This is the deterministic enlargement in the sparse choice lemma. It
allows lists meeting multiple graphs, and charges at most two new vertices
per list part. Toughness and expansion hold for every further enlargement.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees SimpleGraph
open Chvatal.Join (Together ToughOn)
open Chvatal.Join.Sample (Parts Good part_tough scope_tough scope in_scope)
open scoped Classical

universe v

variable {V : Type v} {B : Type*} [DecidableEq V] [Fintype V] [Fintype B] {G F : SimpleGraph V}
    {P : Finset V} {s Q R ρ f d : ℕ} {t p : ℝ} {lists : Set (Set V)}

theorem path_cost (hs : 0 < s) (hp : 0 < p)
    (hbudget : (25 * (s : ℝ) / 6) * (2 + d + 3 / p) ≤ t) :
    0 < t ∧ 4 * (s : ℝ) * ((2 + d + 1 / (p / 3)) / t + 1 / ((100 * s : ℕ) : ℝ)) ≤ 1 := by
  have ht := lt_of_lt_of_le (by positivity) hbudget
  have hx : 4 * (s : ℝ) * ((2 + d + 3 / p) / t) ≤ 24 / 25 := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    linarith only [hbudget]
  have hy : 4 * (s : ℝ) * (1 / (100 * s)) ≤ 1 / 25 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 100 * (s : ℝ))]
    linarith
  refine ⟨ht,?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, one_div (p / 3), inv_div, mul_add]
  linarith only [hx,hy]

/-- Add the internal vertices of the routes and retain every vertex in P. -/
theorem add_paths (L : B → Finset V) (hs : 0 < s) (hj : 41 * Q ≤ 10 * s)
    (hp : 0 < p) (hbudget : (25 * (s : ℝ) / 6) * (2 + d + 3 / p) ≤ t)
    (hR : 2 * (100 * s) * (s + 1) ≤ R) (hex : Expands G P R)
    (hne : ∀ i, (L i).Nonempty) (hdis : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hclosed : ∀ i, ∀ x ∈ L i, G.neighborSet x ⊆ (↑(L i) : Set V))
    (ht : ∀ i, ToughOn G (L i) t) (hsub : F ≤ G) (hf : 0 < f)
    (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hinc : ∀ x, p / 3 * f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ d) :
    ∃ Y : Finset V, P ⊆ Y ∧
      (∀ W ∈ lists, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∀ U : Finset V, Y ⊆ U → ∀ i, Tough (G.induce (↑(U ∩ L i) : Set V)) Q := by
  obtain ⟨ht',hc⟩ := path_cost hs hp hbudget
  have hr : (s + 1) * (100 * s + 100 * s) ≤ R := by
    rw [← two_mul, Nat.mul_comm]
    exact hR
  exact enlarge L hj hs (by positivity) le_rfl hr hex hne hdis hclosed hsub hf
    (fun x ↦ (hdeg x).le) (by positivity) hinc ht' ht hfreq hc

variable {Z : B → Type v} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]

/-- Return the enlargement guarantee on the original vertex types. -/
theorem add_paths_parts (e : ∀ i, Z i ↪ V) {u : ℕ}
    (hs : 0 < s) (hj : 41 * Q ≤ 10 * s)
    (hp : 0 < p) (hbudget : (25 * (s : ℝ) / 6) * (2 + d + 3 / p) ≤ u)
    (hR : 2 * (100 * s) * (s + 1) ≤ R) (hρ : ρ ≤ R) (hex : Expands G P R)
    (hparts : Parts G e) (hne : ∀ i, Nonempty (Z i))
    (ht : ∀ i, Tough (G.comap (e i)) u) (hsub : F ≤ G) (hf : 0 < f)
    (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hinc : ∀ x, p / 3 * f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ d) :
    ∃ Y : Finset V, P ⊆ Y ∧
      (∀ W ∈ lists, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∀ U : Finset V, Y ⊆ U → Good G e U Q ρ := by
  have hn : ∀ i, (scope (e i)).Nonempty :=
    fun i ↦ ⟨_,in_scope (e i) (Classical.choice (hne i))⟩
  obtain ⟨Y,hy,hg,hu⟩ := add_paths (fun i ↦ scope (e i)) hs hj hp hbudget hR hex
    hn hparts.separate hparts.closed (fun i ↦ scope_tough _ (ht i))
    hsub hf hdeg hinc hfreq
  refine ⟨Y,hy,hg,?_⟩
  intro U hU i
  refine ⟨part_tough _ _ (hu _ hU i), hparts.local_expansion ?_ i⟩
  intro A ha
  refine (Nat.mul_le_mul_right _ hρ).trans ((hex A ha).trans (card_le_card ?_))
  intro x hx
  obtain ⟨y, hy', hx'⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y, hy', filter_subset_filter _ (hy.trans hU) hx'⟩

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Levels -/
section

/-!
# Levels and universal sparsity

At the prescribed density the list size is an integer. Above
level one each width to the fourteenth power fits exactly in
the previous patch bound. Level one is left unrestricted.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

lemma list_length : γ * f = (b : ℝ) := by
  norm_num [γ,f,b]

lemma rounded : b = ⌈γ * f⌉₊ := by rw [list_length,Nat.ceil_natCast]

lemma width_pow {i : ℕ} (hi : 2 ≤ i) :
    width i ^ θ = height (i-1) := by
  unfold width θ height
  rw [← Nat.pow_mul,show i-1-1 = i-2 by omega]
  congr 1
  ring

lemma width_aux (j m : ℕ) : (10:ℕ)^m ≤ 10^(m*100^j) :=
  Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))

lemma width_lower (i : ℕ) : 10^(48*10^7) ≤ width i := width_aux (i-2) _

lemma level_exists (n : ℕ) : ∃ i, 1 ≤ i ∧ n ≤ height i := by
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  have hh : n ≤ 672 * 10^7 * 100^n :=
    (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 100) n).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  unfold height
  rw [Nat.add_sub_cancel]
  exact (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) n).trans
    (Nat.pow_le_pow_right (by decide) hh))

def lastLevel (n : ℕ) := Nat.find (level_exists n)

lemma level_spec (n : ℕ) : 1 ≤ lastLevel n ∧ n ≤ height (lastLevel n) :=
  Nat.find_spec (level_exists n)

lemma level_min {i n : ℕ} (hi : 1 ≤ i) (hn : n ≤ height i) : lastLevel n ≤ i :=
  Nat.find_min' (level_exists n) ⟨hi,hn⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G K : SimpleGraph V} {A : Levels V}

structure Stages (G : SimpleGraph V) (A : Levels V) (K : SimpleGraph V) : Prop where
  valid : A.Valid G height b f (lastLevel (Nat.card V)) (lastLevel (Nat.card V))
  closed : ∀ i, 1 ≤ i → i ≤ lastLevel (Nat.card V) → A.Closed G height b f i
  merged : A.Merged G K b f

theorem levels (G : SimpleGraph V) : ∃ A K, Stages G A K := by
  obtain ⟨A,ha,hc⟩ := Levels.exists_levels G height f (lastLevel (Nat.card V))
    (by decide : 0 < b)
  obtain ⟨K,hk⟩ := Levels.merge ha
  exact ⟨A,K,ha,hc,hk⟩

lemma Stages.low (h : Stages G A K) (x : V) : (A.low G f x).card < b :=
  Levels.unsaturated h.valid (by decide) h.closed x

lemma Stages.higher (h : Stages G A K) {D : Finset V} {i : ℕ}
    (hi : 2 ≤ i) (hl : i ≤ lastLevel (Nat.card V)) (hd : ∀ x ∈ D, A.level x = i) :
    Sparse G D f (width i ^ θ) (γ*f) := by
  let M (j : ℕ) := if j = 1 then 0 else width j ^ θ
  have hm (j) (hj : 2 ≤ j) : M j = width j ^ θ := ite_eq_right (by omega)
  rw [← hm i hi]
  apply Levels.sparse h.closed rounded _ _ i (by omega) hl hd
  · rw [list_length,show M 1 = 0 from ite_eq_left rfl,Nat.cast_zero]
    exact Nat.cast_nonneg _
  · intro j hj _
    rw [hm j hj,width_pow hj]

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Toll -/
section

/-!
# The independent set left by a maximal packing

For graphs of order at least 16000⁴, the loss from a split by
toughness can be bounded more closely than in the qualitative
proof. A potential with constant term 2.002 t suffices. Together
with the bound on the final sets this costs 3.003 t per vertex
of the independent set.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules
open scoped Classical

noncomputable section

def toll (t n : ℕ) : ℝ := n + 16 * (n : ℝ)^(3/4 : ℝ) + 2002 / 1000 * t

lemma root_bound {n : ℕ} (hn : 16000^4 ≤ n) : 16000 ≤ (n : ℝ)^(1/4 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num
  exact_mod_cast hn

variable {n s t : ℕ} {I : Type*} [Fintype I]

lemma gain (hn : 16000^4 ≤ n) (m : I → ℕ) (he : n = s + ∑ i, m i) :
    16000 * (n : ℝ)^(3/4 : ℝ) ≤ s +
      16000 * (∑ i, (m i : ℝ)^(3/4 : ℝ)) - 2000 * ∑ i, charge n (m i) := by
  have hh (i : I) : m i ≤ n := by
    rw [he]
    exact (single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
  have hc := sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ charge_gain (hh i))
  rw [← mul_sum, ← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum] at hc
  have he' : (n : ℝ) = s + ∑ i, (m i : ℝ) := by exact_mod_cast he
  have hroot := root_bound hn
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (n : ℝ)^(1/4 : ℝ))
  have hs := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg s)
  linarith only [hc, hs, he', rpow_split n]

theorem toll_split (hn : 16000^4 ≤ n) (m : I → ℕ) (he : n = s + ∑ i, m i)
    (hi : 2 ≤ Nat.card I)
    (hb : s ≤ t * Nat.card I ∨ (s : ℝ) ≤ ∑ i, charge n (m i)) :
    toll t n ≤ ∑ i, toll t (m i) := by
  have hp := gain hn m he
  have he' : (n : ℝ) = s + ∑ i, (m i : ℝ) := by exact_mod_cast he
  have hn' : 2 ≤ (Fintype.card I : ℝ) := by
    rw [Nat.card_eq_fintype_card] at hi
    exact_mod_cast hi
  have ht := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg t)
  unfold toll
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rcases hb with hh | hh
  · rw [Nat.card_eq_fintype_card] at hh
    have hs : (s : ℝ) ≤ t * (Fintype.card I : ℝ) := by exact_mod_cast hh
    have hc := sum_nonneg (s := (univ : Finset I)) (fun i _ ↦ charge_nonneg n (m i))
    linarith only [hp, he', ht, hs, hc]
  · linarith only [hp, he', ht, hh, Nat.cast_nonneg (α := ℝ) t]

lemma toll_small {k : ℕ} (ht : 16000^4 ≤ t) (hn : n ≤ t) (hk : 3003*t ≤ 1000*k) :
    toll t n ≤ k := by
  have hh : (n : ℝ)^(3/4 : ℝ) ≤ (t : ℝ)^(3/4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) (by norm_num)
  have he := mul_le_mul_of_nonneg_left (root_bound ht)
    (Real.rpow_nonneg (Nat.cast_nonneg t) (3/4 : ℝ))
  have hk' : 3003*(t:ℝ) ≤ 1000*k := by exact_mod_cast hk
  unfold toll
  linarith only [hk',hh,he,rpow_split t,Nat.cast_le (α := ℝ) |>.mpr hn]

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X S : Set V} {k f b l : ℕ}

theorem split_large (h : ¬ (Tough G t ∧ Power G (3/4) 1)) (hn : 16000^4 ≤ Nat.card V) :
    CanSplit G (toll t) := by
  by_cases ht : Tough G t
  · have hh : ¬ ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
        (∑ C ∈ (Set.univ : Set (G.induce Sᶜ).ConnectedComponent).toFinite.toFinset,
          charge (Nat.card V) C.supp.ncard) ≤ (S.ncard : ℝ) :=
      fun hp ↦ h ⟨ht, power_of_charge hp⟩
    push Not at hh
    obtain ⟨S, hS, hvol⟩ := hh
    let := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
    refine ⟨S, hS, ?_⟩
    have hh' : (S.ncard : ℝ) ≤
        ∑ C : (G.induce Sᶜ).ConnectedComponent, charge (Nat.card V) C.supp.ncard := by
      simpa using hvol.le
    simpa using toll_split hn (fun C : (G.induce Sᶜ).ConnectedComponent ↦ C.supp.ncard)
      (split_order G S) hS (Or.inr hh') (t := t)
  · unfold Tough at ht
    push Not at ht
    obtain ⟨S, hS, hvol⟩ := ht
    let := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
    refine ⟨S, hS, ?_⟩
    simpa using toll_split hn (fun C : (G.induce Sᶜ).ConnectedComponent ↦ C.supp.ncard)
      (split_order G S) hS (Or.inl hvol.le) (t := t)

theorem large_remainder (h : ∀ Y ⊆ X, t + 1 ≤ Y.ncard →
    ¬ (Tough (G.induce Y) t ∧ Power (G.induce Y) (3/4) 1))
    (ht : 16000^4 ≤ t) (hk : 3003*t ≤ 1000*k) : HasIndependent G X k := by
  apply has_independent_of_split (w := toll t) (m := t+1)
  · intro Y hy hm
    exact split_large (h _ hy hm) (by rw [Nat.card_coe_set_eq]; omega)
  · exact fun _ ha ↦ toll_small ht (Nat.le_of_lt_succ ha) hk
  · intro a
    unfold toll
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

variable [Fintype V] [DecidableEq V] {A : Levels V} {H : ℕ → ℕ} {D : Set (Set V)}

lemma pack_bound (h : Packed (ModuleSet G A l (t+1) t) S D)
    (ht : 16000^4 ≤ t) (hk : 3003*t ≤ 1000*k) (hfk : 2*f ≤ k)
    (hf : 0 < f) (hb : 4*b ≤ f) (hc : A.Closed G H b f l)
    (hn : Nat.card V ≤ H l) (hx : X ⊆ S \ ⋃₀ D)
    {i : ℕ} (hi : 1 ≤ i) (hlevel : ∀ x ∈ X, A.level x = i) :
    HasIndependent G X k := by
  by_cases hl : i ≤ l
  · apply large_remainder _ ht hk
    intro Y hy hY hh
    exact h.maximal Y (hy.trans hx) ((Set.ncard_pos (s := Y)).mp (by omega))
      ⟨⟨hY,hh.1⟩,hh.2,i,hi,hl,fun x hx ↦ hlevel x (hy hx)⟩
  · exact (last_level hc hn hf hb (fun x hx ↦ by rw [hlevel x hx]; omega)).mono hfk

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Additive -/
section

/-!
# Reserve lists across levels

Keep one parity of levels before taking any independent sets.
At the highest remaining level choose an independent set and
discard its lower neighbors. Thus a bound of k per chosen vertex
within each level costs at most k + b across levels of one parity.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {A : Levels V}
    {X P : Finset V} {k f b m l r : ℕ} {H : ℕ → ℕ}

lemma highest {X : Finset V}
    (hu : ∀ v ∈ X, (A.users v).card ≠ f)
    (hl : ∀ v, (A.low G f v).card < b)
    (hp : ∀ x ∈ X, ∀ y ∈ X, A.level x % 2 = A.level y % 2)
    (h : ∀ Y ⊆ X, ∀ i, (∀ x ∈ Y, A.level x = i) →
      HasIndependent G (↑Y : Set V) k) :
    ∃ U ⊆ X, G.IsIndepSet (↑U : Set V) ∧ X.card ≤ (k + b) * U.card := by
  by_cases hn : X.Nonempty
  case neg =>
    exact ⟨∅, empty_subset _, G.isIndepSet_iff.mpr (by simp),
      by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image A.level hn
  let T := X.filter (fun y ↦ A.level y = A.level x)
  have ht : T ⊆ X := filter_subset _ _
  have level : ∀ y ∈ T, A.level y = A.level x := fun _ hy ↦ (mem_filter.mp hy).2
  obtain ⟨I,hi,hI,hc⟩ := (h T ht _ level).finset
  let B := I.biUnion (A.low G f)
  let Y := X \ (T ∪ B)
  have hs : Y ⊆ X := sdiff_subset
  have hoff {y} (hy : y ∈ Y) : y ∉ T ∪ B := (mem_sdiff.mp hy).2
  have hlt : Y.card < X.card := card_lt_card ⟨hs, fun e ↦
    hoff (e hx) (mem_union_left _ (mem_filter.mpr ⟨hx,rfl⟩))⟩
  obtain ⟨U,hU,hInd,hbound⟩ := highest (X := Y) (fun v hv ↦ hu _ (hs hv)) hl
    (fun z hz y hy ↦ hp z (hs hz) y (hs hy)) (fun Z hz ↦ h Z (hz.trans hs))
  have noEdge (z) (hz : z ∈ I) (y) (hy : y ∈ U) : ¬ G.Adj z y := by
    intro he
    have hy' := hs (hU hy)
    have hne : A.level y ≠ A.level x := fun e ↦
      hoff (hU hy) (mem_union_left _ (mem_filter.mpr ⟨hy',e⟩))
    have hm := hmax y hy'
    have hpar := hp x hx y hy'
    exact hoff (hU hy) (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
      ⟨mem_univ _,he,by rw [level z (hi hz)]; omega,hu _ hy'⟩⟩))
  refine ⟨I ∪ U, union_subset (hi.trans ht) (hU.trans hs), ?_, ?_⟩
  · apply G.isIndepSet_iff.mpr
    intro z hz y hy hn he
    rcases mem_union.mp hz with hz|hz <;> rcases mem_union.mp hy with hy|hy
    · exact G.isIndepSet_iff.mp hI hz hy hn he
    · exact noEdge z hz y hy he
    · exact noEdge y hy z hz he.symm
    · exact G.isIndepSet_iff.mp hInd hz hy hn he
  · have hd : Disjoint I U := disjoint_left.mpr fun _ hz hy ↦
      hoff (hU hy) (mem_union_left _ (hi hz))
    have hb : B.card ≤ b * I.card := by
      refine card_biUnion_le.trans ?_
      simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using
        sum_le_sum (s := I) (fun z _ ↦ (hl z).le)
    have hsub : X ⊆ (T ∪ B) ∪ Y := by
      intro v hv
      by_cases h : v ∈ T ∪ B
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,h⟩)
    rw [card_union_of_disjoint hd,Nat.mul_add,Nat.add_mul]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hc hb)) hbound))
termination_by X.card
decreasing_by exact hlt

lemma levels_add (hu : ∀ v ∈ X, (A.users v).card ≠ f)
    (hl : ∀ v, (A.low G f v).card < b)
    (h : ∀ Y ⊆ X, ∀ i, (∀ x ∈ Y, A.level x = i) →
      HasIndependent G (↑Y : Set V) k) :
    ∃ U ⊆ X, G.IsIndepSet (↑U : Set V) ∧ X.card ≤ 2 * ((k + b) * U.card) := by
  obtain ⟨Z,hz,hh,hp⟩ := parity_class A X
  obtain ⟨U,hu',hi,hc⟩ := highest (fun x hx ↦ hu x (hz hx)) hl hp
    (fun Y hy ↦ h Y (hy.trans hz))
  exact ⟨U,hu'.trans hz,hi,hh.trans (Nat.mul_le_mul_left _ hc)⟩

lemma count_full (h : A.Valid G H b f l l)
    (hy : ∀ v, (A.users v).card = f → f ≤ 2000 * (A.users v ∩ P).card) (X : Finset V) :
    f * (X.filter (fun v ↦ (A.users v).card = f)).card ≤
      2000 * (b * (X.biUnion (offers G P)).card) := by
  let S := X.filter (fun v ↦ (A.users v).card = f)
  let N := X.biUnion (offers G P)
  let R (v y : V) := v ∈ A.list y
  have hh (v) (hv : v ∈ S) : f ≤ 2000 * (N.bipartiteAbove R v).card := by
    obtain ⟨hx, he⟩ := mem_filter.mp hv
    refine (hy v he).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro y hy
    obtain ⟨hy, hP⟩ := mem_inter.mp hy
    have hlist := A.mem_users.mp hy
    have hadj := (h.list_adj _ _ hlist).1.symm
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, hx, mem_filter.mpr ⟨hP, hadj⟩⟩, hlist⟩
  have hlo := sum_le_sum hh
  have he (y) (_ : y ∈ N) : (S.bipartiteBelow R y).card ≤ b :=
    (card_le_card (fun _ hx ↦ (mem_filter.mp hx).2)).trans (h.list_size _)
  have hhi := sum_le_sum he
  rw [sum_const, smul_eq_mul, Nat.mul_comm, ← mul_sum,
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R] at hlo
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at hhi
  exact hlo.trans (Nat.mul_le_mul_left _ hhi)

lemma additive_hall (h : A.Valid G H b f l l)
    (hy : ∀ v, (A.users v).card = f → f ≤ 2000 * (A.users v ∩ P).card)
    (hl : ∀ x, (A.low G f x).card < b) (hex : Expands G P r)
    (hprop : ∀ Y ⊆ X, ∀ i, (∀ x ∈ Y, A.level x = i) →
      HasIndependent G (↑Y : Set V) k)
    (hf : 0 < f) (hcost : 2000000 * b * m ≤ f)
    (hr : 2000 * m * (k + b) ≤ 999 * r) :
    m * X.card ≤ (X.biUnion (offers G P)).card := by
  let S := X.filter (fun v ↦ (A.users v).card = f)
  let U := X.filter (fun v ↦ ¬ (A.users v).card = f)
  let N := X.biUnion (offers G P)
  have hX : S.card + U.card = X.card := card_filter_add_card_filter_not _
  have hs : 1000 * m * S.card ≤ N.card := by
    have hh : f * S.card ≤ 2000 * (b * N.card) := count_full h hy X
    apply Nat.le_of_mul_le_mul_left _ hf
    linarith only [Nat.mul_le_mul_left (1000*m) hh, Nat.mul_le_mul_right N.card hcost]
  have hu : 1000 * m * U.card ≤ 999 * N.card := by
    have hu' : U ⊆ X := filter_subset _ _
    obtain ⟨I, hi, hI, hc⟩ := levels_add (A := A) (f := f) (X := U)
      (fun _ hx ↦ (mem_filter.mp hx).2) hl (fun Y hY ↦ hprop Y (hY.trans hu'))
    have hh : r * I.card ≤ N.card :=
      (hex _ hI).trans (card_le_card (biUnion_subset.mpr fun x hx _ hy ↦
        mem_biUnion.mpr ⟨x, hu' (hi hx), hy⟩))
    linarith only [Nat.mul_le_mul_left (1000*m) hc, Nat.mul_le_mul_right I.card hr, Nat.mul_le_mul_left 999 hh]
  change m * X.card ≤ N.card
  rw [← hX, Nat.mul_add]
  linarith only [hs, hu]

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Reserve -/
section

/-!
# Packing modules and cores and reserving lists

The host selection is used here only through its size, the
lower bounds on its intersection with full lists of users, and
its expansion for independent sets. The analogous statement
inside a module only needs size and expansion.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K : SimpleGraph V} {A : Levels V}
    {X P : Finset V} {D : Set (Set V)}

def cost : ℕ := 3003 * t₂ / 1000

abbrev Family (G : SimpleGraph V) (A : Levels V) (P : Finset V) (D : Set (Set V)) :=
  Packed (ModuleSet G A (lastLevel (Nat.card V)) m₀ t₂) (↑P : Set V)ᶜ D

lemma Stages.remainder (h : Stages G A K) (hp : Family G A P D)
    (hx : (↑X : Set V) ⊆ (↑P : Set V)ᶜ \ ⋃₀ D) (i : ℕ)
    (hi : ∀ x ∈ X, A.level x = i) : HasIndependent G (↑X : Set V) cost := by
  by_cases hn' : X.Nonempty
  · obtain ⟨x,hx'⟩ := hn'
    have h₁ := (h.valid.bounds x).1.trans_eq (hi x hx')
    have hs := level_spec (Nat.card V)
    exact pack_bound hp (by decide) (by decide) (by decide) (by decide) (by decide)
      (h.closed _ hs.1 le_rfl) hs.2 hx h₁ hi
  · rw [not_nonempty_iff_eq_empty.mp hn',coe_empty]
    exact ⟨∅,Set.Subset.refl _,G.isIndepSet_iff.mpr (by simp),by simp⟩

theorem Stages.outer_lists (h : Stages G A K) (hp : Family G A P D)
    (hy : ∀ v, (A.users v).card = f → f ≤ 2000 * (A.users v ∩ P).card)
    (hex : Expands G P ρ₀)
    (hx : (↑X : Set V) ⊆ (↑P : Set V)ᶜ \ ⋃₀ D) : Modules.Children G X P l₀ := by
  apply children
  intro Y hY
  exact additive_hall h.valid hy h.low hex
    (fun Z hZ ↦ h.remainder hp (fun _ hz ↦ hx (hY (hZ hz))))
    (by decide) (by decide) (by decide)

def HasFactor (G : SimpleGraph V) :=
  ∃ F ≤ G, ∀ x, (F.neighborSet x).ncard = f

omit [DecidableEq V] in
lemma Family.factor (hp : Family G A P D) (i : ↥D) : HasFactor (G.induce i.val) := by
  obtain ⟨hs,ht⟩ := (hp.good _ i.property).2.2.1
  exact (module_factors ht (by rwa [Nat.card_coe_set_eq])).1

lemma Family.sparse (hp : Family G A P D) (h : Stages G A K) (i : ↥D) :
    ∃ j, 1 ≤ j ∧ j ≤ lastLevel (Nat.card V) ∧ (∀ x ∈ i.val, A.level x = j) ∧
      (2 ≤ j → Sparse G i.val.toFinset f (width j ^ θ) (γ*f)) := by
  obtain ⟨j,hj,hj',hs⟩ := (hp.good _ i.property).2.2.2.2
  exact ⟨j,hj,hj',hs,fun h₂ ↦ h.higher h₂ hj' (fun x hx ↦ hs x (Set.mem_toFinset.mp hx))⟩

theorem modules [Nonempty V] (h : Stages G A K)
    (hsize : 2 * P.card ≤ Nat.card V)
    (hy : ∀ v, (A.users v).card = f → f ≤ 2000 * (A.users v ∩ P).card)
    (hex : Expands G P ρ₀) :
    ∃ (D : Set (Set V)) (B : Finset V), Family G A P D ∧ D.Nonempty ∧
      (↑B : Set V) = (↑P : Set V)ᶜ \ ⋃₀ D ∧ Modules.Children G B P l₀ ∧
      ∀ i : ↥D, HasFactor (G.induce i.val) := by
  obtain ⟨D,hp⟩ := pack (ModuleSet G A (lastLevel (Nat.card V)) m₀ t₂) (↑P : Set V)ᶜ
  let B := ((↑P : Set V)ᶜ \ ⋃₀ D).toFinset
  have hb : (↑B : Set V) = (↑P : Set V)ᶜ \ ⋃₀ D := Set.coe_toFinset _
  have hc := h.outer_lists hp hy hex hb.subset
  refine ⟨D,B,hp,?_,hb,hc,Family.factor hp⟩
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.sUnion_empty, Set.sdiff_empty] at hb
  have hc' := hc.card
  have he := (↑P : Set V).ncard_add_ncard_compl
  rw [← hb,Set.ncard_coe_finset,Set.ncard_coe_finset] at he
  have hpos := Nat.card_pos (α := V)
  unfold l₀ at hc'
  omega

theorem cores (ht : Tough G t₂) (ho : m₀ ≤ Nat.card V)
    (hsize : 2 * P.card ≤ Nat.card V) (hex : Expands G P ρPlus) :
    ∃ (D : Set (Set V)) (B : Finset V), Packed (Core G n₀ t₁) (↑P : Set V)ᶜ D ∧ D.Nonempty ∧
      (↑B : Set V) = (↑P : Set V)ᶜ \ ⋃₀ D ∧ Modules.Children G B P l₀ ∧
      ∀ i : ↥D, HasFactor (G.induce i.val) := by
  obtain ⟨D,hp⟩ := pack (Core G n₀ t₁) (↑P : Set V)ᶜ
  let B := ((↑P : Set V)ᶜ \ ⋃₀ D).toFinset
  have hb : (↑B : Set V) = (↑P : Set V)ᶜ \ ⋃₀ D := Set.coe_toFinset _
  have hc := core_lists (m := l₀) hex hp (by decide) hb.subset (by decide)
  refine ⟨D,B,hp,?_,hb,hc,?_⟩
  · apply hp.core_nonempty (by decide) (ht.weaken (by decide : 10^40 ≤ t₂))
      ((by decide : 2 * 10^40 + 1 ≤ m₀).trans ho) _ (by decide)
    have he := (↑P : Set V).ncard_add_ncard_compl
    rw [Set.ncard_coe_finset] at he
    omega
  · intro i
    obtain ⟨hs,ht⟩ := (hp.good _ i.property).2.2
    exact core_factor ht (by rwa [Nat.card_coe_set_eq])

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Partitions -/
section

/-!
# List partitions for the first sampling family

A row of order n can be split into at most ⌈n/p⌉ parts of
order at most p. Through each vertex, a row contributes at most
p − 1 other vertices to the conflict relation. The allowance of
two extra entries per part then sums to twice the number of parts.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules Join
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {p a j : ℕ}
    {U : Finset V} {B : Set (Finset V)} {L : Set (Set V)}

structure Cuts (U : Finset V) (p j : ℕ) (D : Finset (Finset V)) : Prop where
  cover : D.biUnion id = U
  apart : (↑D : Set (Finset V)).PairwiseDisjoint id
  count : D.card ≤ j
  size : ∀ W ∈ D, W.card ≤ p

lemma cut_exists (h : U.card ≤ j * p) : ∃ D, Cuts U p j D := by
  induction j generalizing U with
  | zero =>
    have hu : U = ∅ := card_eq_zero.mp (by simpa using h)
    subst U
    exact ⟨∅,by constructor <;> simp⟩
  | succ j ih =>
    by_cases he : U.card ≤ p
    · refine ⟨{U},?_⟩
      constructor <;> simp [he]
    obtain ⟨W,hw,hn⟩ := exists_subset_card_eq (le_of_not_ge he)
    have hc : (U \ W).card ≤ j * p := by
      rw [card_sdiff_of_subset hw,hn]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨D,hd⟩ := ih hc
    have hj (Z) (hz : Z ∈ D) : Disjoint W Z := by
      refine disjoint_left.mpr ?_
      intro x hx hx'
      have hs : x ∈ D.biUnion id := mem_biUnion.mpr ⟨Z,hz,hx'⟩
      rw [hd.cover] at hs
      exact (mem_sdiff.mp hs).2 hx
    refine ⟨insert W D,?_,?_,(card_insert_le _ _).trans (Nat.succ_le_succ hd.count),?_⟩
    · rw [biUnion_insert,hd.cover]
      exact union_sdiff_of_subset hw
    · intro Z hz Z' hz' hne
      rcases mem_insert.mp hz with rfl|ha <;> rcases mem_insert.mp hz' with rfl|ha'
      · exact (hne rfl).elim
      · exact hj _ ha'
      · exact (hj _ ha).symm
      · exact hd.apart ha ha' hne
    · intro Z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hn.le
      · exact hd.size _ hz

def partsNeeded (n p : ℕ) := (n + (p-1)) / p

lemma parts_cover (n : ℕ) (hp : 0 < p) : n ≤ partsNeeded n p * p := by
  unfold partsNeeded
  have hh := Nat.mod_add_div (n + (p-1)) p
  have hm := Nat.mod_lt (n + (p-1)) hp
  rw [Nat.mul_comm]
  omega

def Controls (L : Set (Set V)) (U : Finset V) (j : ℕ) :=
  ∀ P Y : Finset V, (∀ W ∈ L, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) →
    (U ∩ Y).card ≤ (U ∩ P).card + 2*j

lemma Controls.mono {L' : Set (Set V)} (h : Controls L U j) (hs : L ⊆ L') :
    Controls L' U j := fun P Y hY ↦ h P Y (fun W hw ↦ hY W (hs hw))

variable {D : Finset (Finset V)}

lemma Cuts.controls (h : Cuts U p j D) (hl : ∀ W ∈ D, (↑W : Set V) ∈ L) :
    Controls L U j := by
  intro P Y hY
  have count (Z : Finset V) : (U ∩ Z).card = ∑ W ∈ D, (W ∩ Z).card := by
    have he : U ∩ Z = D.biUnion (fun W ↦ W ∩ Z) := by
      rw [← h.cover]
      ext x
      simp only [mem_biUnion,mem_inter,id_eq]
      exact ⟨fun ⟨⟨W,hw,hx⟩,hz⟩ ↦ ⟨W,hw,hx,hz⟩,fun ⟨W,hw,hx,hz⟩ ↦ ⟨⟨W,hw,hx⟩,hz⟩⟩
    rw [he]
    exact card_biUnion (fun W hw Z' hz' hne ↦
      (h.apart hw hz' hne).mono inter_subset_left inter_subset_left)
  have hh (W) (hw : W ∈ D) : (W ∩ Y).card ≤ (W ∩ P).card + 2 := by
    have hn := hY _ (hl W hw)
    rw [← coe_inter,← coe_inter,Set.ncard_coe_finset,Set.ncard_coe_finset,
      inter_comm Y,inter_comm P] at hn
    exact hn
  rw [count,count]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm D.card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h.count) _

lemma Cuts.pick (h : Cuts U p j D) {x : V} (hx : x ∈ U) :
    ∃ W ∈ D, x ∈ W ∧ ∀ Z ∈ D, x ∈ Z → Z = W := by
  rw [← h.cover] at hx
  obtain ⟨W,hw,hx⟩ := mem_biUnion.mp hx
  exact ⟨W,hw,hx,fun Z hz he ↦ by
    by_contra hn
    exact disjoint_left.mp (h.apart hz hw hn) he hx⟩

variable [Fintype V]

theorem partition_lists (hp : 0 < p) (hB : ∀ x, {W | W ∈ B ∧ x ∈ W}.ncard ≤ a) :
    ∃ L : Set (Set V), (∀ x, {y | Together L x y}.ncard ≤ 1 + a * (p-1)) ∧
      ∀ U ∈ B, Controls L U (partsNeeded U.card p) := by
  choose D hd using fun U : Finset V ↦ cut_exists (U := U) (parts_cover U.card hp)
  let L : Set (Set V) := {S | ∃ U ∈ B, ∃ W ∈ D U, (↑W : Set V) = S}
  refine ⟨L,?_,fun U hu ↦ (hd U).controls (fun W hw ↦ ⟨U,hu,W,hw,rfl⟩)⟩
  intro x
  let R := {U | U ∈ B ∧ x ∈ U}
  choose W hw hx hu using fun U : ↥R ↦ (hd U.val).pick U.property.2
  let Z := univ.biUnion (fun U : ↥R ↦ (W U).erase x)
  have hs : {y | Together L x y} ⊆ (↑(insert x Z) : Set V) := by
    rintro y ⟨_,⟨U,hU,F,hF,rfl⟩,hx',hy⟩
    by_cases he : y = x
    · exact mem_insert.mpr (.inl he)
    have hxu : x ∈ U := by
      rw [← (hd U).cover]
      exact mem_biUnion.mpr ⟨F,hF,hx'⟩
    let u : ↥R := ⟨U,hU,hxu⟩
    have he' : F = W u := hu u F hF hx'
    subst F
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨u,mem_univ _,mem_erase.mpr ⟨he,hy⟩⟩))
  have hz : Z.card ≤ a * (p-1) := by
    refine card_biUnion_le.trans ?_
    have h (u : ↥R) (_ : u ∈ univ) : ((W u).erase x).card ≤ p-1 := by
      rw [card_erase_of_mem (hx u)]
      exact Nat.sub_le_sub_right ((hd u.val).size _ (hw u)) 1
    refine (sum_le_sum h).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact Nat.mul_le_mul_right _ (hB x)
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at hc
  exact hc.trans ((card_insert_le _ _).trans (by omega))

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Bank -/
section

/-!
# The lists at the first selection

The host factor contributes lists of length 10⁹. Every other
list has length at least b. The incidence bound for the second
group needs to count the lists of users separately. A vertex
lies in at most b such lists, since each user records at most
b entries.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

def dFirst : ℕ := 14001 * (f / 1000)
def pFirst : ℝ := 0.0195

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V} {A : Levels V}

def longRows (A : Levels V) (K : SimpleGraph V) :=
  rows (offers K univ) b ∪ rows A.list b ∪ rows A.users f

def hostRows (F : SimpleGraph V) := rows (offers F univ) f₀

def allRows (A : Levels V) (K F : SimpleGraph V) := hostRows F ∪ longRows A K

lemma Stages.long_bank (h : Stages G A K) : Bank (longRows A K) b f (2*f+b) := by
  have hb₁ := bank_nbrs (b := b) h.merged.maxDegree
  have hb₂ : Bank (rows A.list b) b f f :=
    bank_rows (fun x ↦ (h.valid.list_size _).trans (by decide)) h.valid.load
  have hb₃ : Bank (rows A.users f) f f b := by
    refine bank_rows h.valid.load ?_
    intro x
    refine (card_le_card ?_).trans (h.valid.list_size x)
    intro y hy
    exact A.mem_users.mp (mem_filter.mp hy).2
  have hb₄ : Bank (rows A.users f) b f b :=
    ⟨fun U hu ↦ ⟨(by decide : b ≤ f).trans (hb₃.size U hu).1,(hb₃.size U hu).2⟩,hb₃.count⟩
  rw [two_mul]
  exact (hb₁.union hb₂).union hb₄

omit [DecidableEq V] in
lemma host_bank (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    Bank (hostRows F) f₀ f₀ f₀ := by
  refine bank_nbrs ?_
  intro x
  rw [Join.offers_card,coe_univ,Set.inter_univ,hd]

omit [DecidableEq V] in
lemma host_row (hd : ∀ x, (F.neighborSet x).ncard = f₀) (x : V) :
    offers F univ x ∈ hostRows F := by
  refine ⟨x,?_,rfl⟩
  change f₀ ≤ (offers F univ x).card
  rw [Join.offers_card,coe_univ,Set.inter_univ,hd]

lemma Stages.bank (h : Stages G A K) (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    Bank (allRows A K F) f₀ f (4*f) := by
  have h₁ := host_bank hd
  have h₂ := h.long_bank
  constructor
  · intro U hu
    rcases hu with hu|hu
    · exact ⟨(h₁.size U hu).1,(h₁.size U hu).2.trans (by decide)⟩
    · exact ⟨(by decide : f₀ ≤ b).trans (h₂.size U hu).1,(h₂.size U hu).2⟩
  · intro x
    have hh : {U | U ∈ allRows A K F ∧ x ∈ U} =
        {U | U ∈ hostRows F ∧ x ∈ U} ∪ {U | U ∈ longRows A K ∧ x ∈ U} := by
      ext U
      exact or_and_right
    rw [hh]
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add (h₁.count x) (h₂.count x)).trans
      (by decide))

lemma Stages.ordinary (h : Stages G A K) (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    Ordinary f₀ (row (allRows A K F)) (sizes (allRows A K F)) :=
  (h.bank hd).ordinary le_rfl (by decide)

lemma host_lists (K : SimpleGraph V) (A : Levels V) (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    FactorLists F f₀ (row (allRows A K F)) (sizes (allRows A K F)) := by
  intro x
  refine ⟨⟨offers F univ x,Or.inl (host_row hd x)⟩,?_,?_⟩
  · ext y
    change y ∈ offers F univ x ↔ F.Adj x y
    exact mem_filter.trans (and_iff_right (mem_univ _))
  · change (offers F univ x).card = f₀
    rw [Join.offers_card,coe_univ,Set.inter_univ,hd]

def firstParts (U : Finset V) := partsNeeded U.card (if U.card = f₀ then 10^5 else 8)

lemma Stages.partitions (h : Stages G A K) (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    ∃ L : Set (Set V), (∀ x, {y | Join.Together L x y}.ncard ≤ dFirst) ∧
      ∀ U ∈ allRows A K F, Controls L U (firstParts U) := by
  obtain ⟨L,hl,hc⟩ := partition_lists (by decide : 0 < 10^5) (host_bank hd).count
  obtain ⟨M,hm,hc'⟩ := partition_lists (by decide : 0 < 8) h.long_bank.count
  refine ⟨L ∪ M,?_,?_⟩
  · intro x
    have hs : {y | Join.Together (L ∪ M) x y} ⊆
        {y | Join.Together L x y} ∪ {y | Join.Together M x y} := by
      rintro y ⟨W,hw,hxy⟩
      exact hw.elim (fun h ↦ .inl ⟨W,h,hxy⟩) (fun h ↦ .inr ⟨W,h,hxy⟩)
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add (hl x) (hm x)).trans (by decide)))
  · intro U hu
    unfold firstParts
    rcases hu with hu|hu
    · obtain ⟨ha,hb⟩ := (host_bank hd).size _ hu
      rw [ite_eq_left (le_antisymm hb ha)]
      exact (hc U hu).mono Set.subset_union_left
    · have he := (by decide : f₀ < b).trans_le (h.long_bank.size U hu).1
      rw [ite_eq_right he.ne']
      exact (hc' U hu).mono Set.subset_union_right

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Scales -/
section

/-!
# Four quantitative choices

Each row specifies a probability, the available toughness and
independent set expansion, the bound on the conflict neighborhoods
of list parts, and the required output. The checks include the
actual joining cost and the expansion required for the enlarged
set. The last two rows inherit expansion from earlier selections.
-/

namespace Chvatal.V49.Quant

noncomputable section

def pPlus : ℝ := 1 / (4*k)
def pInner : ℝ := 0.19
def dPlus : ℕ := 1961 * k * (f / 1000)
def dOuter : ℕ := 20*f₀+11

def partitions (τ : ℕ) := (41*τ + 9) / 10

def gFirst : ℕ := 8394675 * 10^45
def gPlus : ℕ := 5117 * 10^42
def gInner : ℕ := 452631578947368421052631578947368422
def gOuter : ℕ := 5657894736842105263157895

structure Scale (p : ℝ) (k u r d τ ρ g : ℕ) : Prop where
  range : 10^7 ≤ k ∧ k ≤ 10^30
  prob : 1 / (4*(k:ℝ)) ≤ p ∧ p ≤ 0.19
  tough : 0 < τ ∧ 0 < u
  rounds : 41*τ ≤ 10*partitions τ ∧ 0 < partitions τ
  expansion : 104*g ≤ 100*r
  demand : 1.075 * ((10^3*k^3 : ℕ) : ℝ) ≤ p*g ∧ 1.075 * ρ ≤ p*g ∧
    1.075 * ((2*(100*partitions τ)*(partitions τ+1) : ℕ) : ℝ) ≤ p*g
  lower : (ρ:ℝ) ≤ (49/50) * (0.95*p) * g ∧
    (((partitions τ+1)*(100*partitions τ+100*partitions τ) : ℕ) : ℝ) ≤ (49/50) * (0.95*p) * g
  budget : (25*(partitions τ : ℝ)/6)*(2+d+3/p) ≤ u
  cost : 4 * (partitions τ : ℝ) *
    ((2 + d + 1 / (p/3)) / u + 1 / (100*(partitions τ : ℝ))) ≤ 1

lemma first_scale : Scale pFirst (10^7) t₀ t₀ dFirst τ₀ ρ₀ gFirst := by
  constructor <;> norm_num [partitions,pFirst,t₀,dFirst,f,τ₀,ρ₀,t₂,gFirst]

lemma plus_scale : Scale pPlus k t₂ t₂ dPlus τPlus ρPlus gPlus := by
  constructor <;> norm_num [partitions,pPlus,k,t₂,dPlus,τPlus,ρPlus,f,gPlus]

lemma inner_scale : Scale pInner (10^7) τPlus ρPlus 11 2 q gInner := by
  constructor <;> norm_num [partitions,pInner,τPlus,ρPlus,f,q,gInner]

lemma outer_scale : Scale pInner (10^7) τ₀ ρ₀ dOuter τ' 1 gOuter := by
  constructor <;> norm_num [partitions,pInner,τ₀,ρ₀,t₂,dOuter,f₀,τ',gOuter]

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Expansion -/
section

/-!
# Translating the independent sets into tests for the first draw

The same expansion pays for the target in each graph and for
the partitions needed to make the chosen set tough. Grouping
the tests by actual size gives the incidence bound used in the
sampling convention.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {p ν : ℝ} {a u r d τ ρ g ℓ : ℕ}

def needed (τ ρ : ℕ) := max ρ (2*(100*partitions τ)*(partitions τ+1))

lemma Scale.enough (h : Scale p a u r d τ ρ g) :
    50 * (needed τ ρ : ℝ) ≤ 0.95 * p * (49 * g) := by
  obtain ⟨hl,hr⟩ := h.lower
  unfold needed
  rw [Nat.cast_max]
  have he : 2*(100*partitions τ)*(partitions τ+1) =
      (partitions τ+1)*(100*partitions τ+100*partitions τ) := by ring
  rw [he]
  linarith only [max_le hl hr]

lemma Scale.pos (h : Scale p a u r d τ ρ g) : 0 < p := by
  have hh : 0 < a := (by decide : 0 < 10^7).trans_le h.range.1
  exact lt_of_lt_of_le (by positivity) h.prob.1

structure Rate (p ν : ℝ) (a g ℓ : ℕ) : Prop where
  cutoff : Sampling.Cutoff ν ℓ
  large : 10^3*a^3 ≤ g
  long : ℓ ≤ g
  lower : 10/(a:ℝ)^3 ≤ ν
  upper : 2000*ν ≤ p

lemma first_rate : Rate pFirst 0.000001 (10^7) gFirst f₀ := by
  refine ⟨Sampling.medium,by decide,by decide,?_,?_⟩ <;> norm_num [pFirst]

lemma plus_rate : Rate pPlus (10/(k:ℝ)^3) k gPlus (10^3*k^3) := by
  refine ⟨Sampling.low (by decide) (by decide),by decide,by decide,le_rfl,?_⟩
  norm_num [pPlus,k]

lemma inner_rate : Rate pInner 0.00004 (10^7) gInner (10^7) := by
  refine ⟨Sampling.high,by decide,by decide,?_,?_⟩ <;> norm_num [pInner]

lemma outer_rate : Rate pInner 0.00004 (10^7) gOuter (10^7) := by
  refine ⟨Sampling.high,by decide,by decide,?_,?_⟩ <;> norm_num [pInner]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma Scale.expansion_input (h : Scale p a u r d τ ρ g)
    (hex : ∀ I : Set V, G.IsIndepSet I → r * I.ncard ≤ (neighbors G I).ncard) :
    Rows.ExpandsBy G g := by
  intro I hi
  have hc : 104 * (g:ℝ) ≤ 100 * r := by exact_mod_cast h.expansion
  have hh : (r:ℝ) * I.ncard ≤ (neighbors G I).ncard := by exact_mod_cast hex I hi
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg I.ncard),hh]

theorem Scale.test_rows (h : Scale p a u r d τ ρ g) (ht : Rate p ν a g ℓ)
    (hex : ∀ I : Set V, G.IsIndepSet I → r * I.ncard ≤ (neighbors G I).ncard) :
    ∃ (H : Finset (Set V)) (A : ↥H → Finset V), (∀ i, ℓ ≤ (A i).card) ∧
      (∀ x z, ((tests A (fun i ↦ (A i).card) x z).card : ℝ) ≤ Real.exp (ν*z/4)) ∧
      ∀ P : Finset V, (∀ i, 0.95*p*(A i).card ≤ ((A i ∩ P).card : ℝ)) →
        Expands G P (needed τ ρ) := by
  obtain ⟨H,L,hs,hf,hc⟩ := Rows.independent_lists
    (ht.cutoff.positive.trans_le ht.long) (h.expansion_input hex)
  let A (D : ↥H) := (L D.val).toFinset
  let m (D : ↥H) := (L D.val).ncard
  have he (D : ↥H) : (A D).card = m D := by
    rw [← Set.ncard_coe_finset]
    simp [A,m]
  refine ⟨H,A,?_,?_,?_⟩
  · intro D
    obtain ⟨hd,hd',_⟩ := hs D.val D.property
    rw [he]
    exact ht.long.trans ((Nat.le_mul_of_pos_right _ hd).trans_eq hd'.symm)
  · intro x z
    rw [show (fun i ↦ (A i).card) = m from funext he]
    by_cases hz : (tests A m x z).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hz]
      simpa using (Real.exp_pos (ν*z/4)).le
    obtain ⟨D,hd⟩ := hz
    obtain ⟨hd',hD,_⟩ := hs D.val D.property
    have hz' : z = g * D.val.ncard := (mem_filter.mp hd).2.symm.trans hD
    rw [hz']
    refine le_trans ?_ (Sampling.Cutoff.expansion h.range.1 h.range.2 ht.large ht.lower hd')
    have hle : (tests A m x (g * D.val.ncard)).card ≤
        (H.filter (fun E ↦ x ∈ L E ∧ (L E).ncard = g * D.val.ncard)).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro E hE
        obtain ⟨he₁,he₂⟩ := mem_filter.mp hE
        exact mem_filter.mpr ⟨E.property,Set.mem_toFinset.mp (mem_filter.mp he₁).2,he₂⟩
      · exact Subtype.val_injective.injOn
    have hn := hle.trans (hf _ _ hd')
    rw [show (10:ℝ)^4 = 10000 by norm_num]
    exact_mod_cast hn
  · intro P hP
    have hp := h.pos
    refine Join.expands_of_lists (by positivity) h.enough hc ?_
    intro D hd
    let E : ↥H := ⟨D,hd⟩
    have hh := hP E
    rw [he,← Set.ncard_coe_finset,coe_inter] at hh
    have ha : (↑(A E) : Set V) = L D := Set.coe_toFinset _
    rw [ha] at hh
    exact hh

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Embedded -/
section

/-!
# Embedded lists

When a sampling is restricted to a selected set, the rows
that lie inside it retain their lengths and incidence bounds.
This applies both to the reserve lists and to the intersections
of the original factor neighborhoods with the selected set.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V W I J : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] [Fintype J] {S : I → Finset V} {e : W ↪ V} {a b d ℓ : ℕ}

lemma ordinary_of_total (h : ∀ i, ℓ ≤ (S i).card) (hl : a ≤ ℓ^4)
    (hs : ∀ x, (testsAt S x).card ≤ a) : Ordinary ℓ S (fun i ↦ (S i).card) := by
  refine ⟨fun _ ↦ le_rfl,h,?_⟩
  intro x r
  let T := tests S (fun i ↦ (S i).card) x r
  by_cases hn : T.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hr := (h i).trans_eq (mem_filter.mp hi).2
    exact (card_le_card (filter_subset _ _)).trans
      ((hs x).trans (hl.trans (Nat.pow_le_pow_left hr _)))
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

lemma indexed_cuts [Fintype V] (hp : 0 < b) (h : ∀ x, (testsAt S x).card ≤ a) :
    ∃ L : Set (Set V), (∀ x, {y | Join.Together L x y}.ncard ≤ 1 + a*(b-1)) ∧
      ∀ i, Controls L (S i) (partsNeeded (S i).card b) := by
  have hc (x) : {U | U ∈ Set.range S ∧ x ∈ U}.ncard ≤ a := by
    have hs : {U | U ∈ Set.range S ∧ x ∈ U} ⊆ S '' (↑(testsAt S x) : Set I) := by
      rintro _ ⟨⟨i,rfl⟩,hx⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans ?_)
    rw [Set.ncard_coe_finset]
    exact h x
  obtain ⟨L,hl,hc'⟩ := partition_lists hp hc
  exact ⟨L,hl,fun i ↦ hc' _ ⟨i,rfl⟩⟩

lemma sum_load (S : I → Finset V) (T : J → Finset V)
    (hS : ∀ x, (testsAt S x).card ≤ a) (hT : ∀ x, (testsAt T x).card ≤ d) (x : V) :
    (testsAt (Sum.elim S T) x).card ≤ a + d := by
  have he : testsAt (Sum.elim S T) x = (testsAt S x).disjSum (testsAt T x) := by
    ext z
    cases z <;> simp [testsAt]
  rw [he,card_disjSum]
  exact Nat.add_le_add (hS _) (hT _)

lemma pull_load (e : W ↪ V) (S : I → Finset V)
    (hS : ∀ x, (testsAt S x).card ≤ a) (x : W) :
    (testsAt (fun i ↦ part e (S i)) x).card ≤ a := by
  refine (card_le_card ?_).trans (hS (e x))
  exact fun _ hx ↦ mem_filter.mpr ⟨mem_univ _,mem_part.mp (mem_filter.mp hx).2⟩

omit [DecidableEq W] in
lemma pull_count {U : Finset V} (hu : U ⊆ scope e) : (part e U).card = U.card := by
  rw [← card_image_of_injective _ e.injective,part_image,inter_eq_left.mpr hu]

lemma pull_inter {U : Finset V} (hu : U ⊆ scope e) (P : Finset W) :
    (part e U ∩ P).card = (U ∩ P.image e).card := by
  rw [← card_image_of_injective _ e.injective,image_inter _ _ e.injective,
    part_image,inter_eq_left.mpr hu]

lemma reserve_load (hd : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (x : V) :
    (testsAt S x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hn
  exact disjoint_left.mp (hd hn) (mem_filter.mp hi).2 (mem_filter.mp hj).2

lemma reserve_cuts [Fintype V] (hd : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hs : ∀ i, (S i).card = 340) :
    ∃ L : Set (Set V), (∀ x, {y | Join.Together L x y}.ncard ≤ 11) ∧
      ∀ i, Controls L (S i) 31 := by
  obtain ⟨L,hl,hc⟩ := indexed_cuts (by decide : 0 < 11) (reserve_load hd)
  refine ⟨L,hl,fun i ↦ ?_⟩
  have hh := hc i
  rw [hs] at hh
  exact hh

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.First -/
section

/-!
# Adjoining the two prescribed vertices

The first choice is used before and after the two vertices are
adjoined. The inequalities for each family absorb the extra
two entries. Summing over the factor neighborhoods gives the
size of the enlarged set and hence the existence of a module.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V} {A : Levels V}
    {P Y U : Finset V} {x y : V}

structure FirstDraw (G : SimpleGraph V) (A : Levels V) (K F : SimpleGraph V)
    (Y : Finset V) : Prop where
  robust : ∀ U : Finset V, Y ⊆ U → Tough (G.induce (↑U : Set V)) τ₀
  expansion : Expands G Y ρ₀
  rows : ∀ U ∈ allRows A K F, 0.95 * pFirst * U.card ≤ ((U ∩ Y).card : ℝ) ∧
    ((U ∩ Y).card : ℝ) ≤ 1.05 * pFirst * U.card + 2 * firstParts U

structure FirstSet (G : SimpleGraph V) (A : Levels V) (K F : SimpleGraph V)
    (P : Finset V) : Prop where
  tough : Tough (G.induce (↑P : Set V)) τ₀
  expansion : Expands G P ρ₀
  lower : ∀ U ∈ allRows A K F, 18 * U.card ≤ 1000 * (U ∩ P).card
  upper : ∀ U ∈ longRows A K, 1000 * (U ∩ P).card ≤ 271 * U.card
  host : ∀ v, 18 * f₀ ≤ 1000 * (offers F P v).card ∧ 10000 * (offers F P v).card ≤ 205*f₀
  size : Nat.card V ≤ 200 * P.card ∧ 2 * P.card ≤ Nat.card V

omit [DecidableEq V] in
lemma host_size (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (h : ∀ v, 18 * f₀ ≤ 1000 * (offers F P v).card ∧
      10000 * (offers F P v).card ≤ 205*f₀) :
    Nat.card V ≤ 200 * P.card ∧ 2 * P.card ≤ Nat.card V := by
  have ha := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (h v).1)
  have hc := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (h v).2)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,factor_sum hd] at ha hc
  rw [Nat.card_eq_fintype_card]
  unfold f₀ at ha hc
  omega

omit [Fintype V] in
lemma two_more (U Y : Finset V) (x y : V) :
    (U ∩ insert x (insert y Y)).card ≤ (U ∩ Y).card + 2 := by
  have hs : U ∩ insert x (insert y Y) ⊆ insert x (insert y (U ∩ Y)) := by
    intro v hv
    obtain ⟨hu,hv⟩ := mem_inter.mp hv
    simp only [mem_insert] at hv ⊢
    exact hv.imp_right (fun h ↦ h.imp_right (fun h ↦ mem_inter.mpr ⟨hu,h⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_insert_le _ _)))

lemma adjoin (ha : Stages G A K) (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (h : FirstDraw G A K F Y) (x y : V) :
    FirstSet G A K F (insert x (insert y Y)) := by
  let P := insert x (insert y Y)
  have hs : Y ⊆ P := (subset_insert _ _).trans (subset_insert _ _)
  have hlo (U) (hu : U ∈ allRows A K F) : 18 * U.card ≤ 1000 * (U ∩ P).card := by
    have hh := (h.rows _ hu).1
    unfold pFirst at hh
    have hi : ((U ∩ Y).card : ℝ) ≤ (U ∩ P).card := Nat.cast_le.mpr
      (card_le_card (inter_subset_inter_left hs))
    have hc : 18 * (U.card : ℝ) ≤ 1000 * (U ∩ P).card := by
      linarith only [hi,hh,Nat.cast_nonneg (α := ℝ) U.card]
    exact_mod_cast hc
  have hhi (U) (hu : U ∈ allRows A K F) :
      40000 * (U ∩ P).card ≤ 819 * U.card + 80000 * firstParts U + 80000 := by
    have hh := (h.rows _ hu).2
    unfold pFirst at hh
    have he : (↑(U ∩ P).card : ℝ) ≤ (U ∩ Y).card + 2 := by exact_mod_cast two_more U Y x y
    have hc : 40000 * ((U ∩ P).card : ℝ) ≤ 819 * U.card + 80000 * firstParts U + 80000 := by
      linarith only [hh,he]
    exact_mod_cast hc
  have hf (v) : 18 * f₀ ≤ 1000 * (offers F P v).card ∧
      10000 * (offers F P v).card ≤ 205*f₀ := by
    have hu : offers F univ v ∈ allRows A K F := .inl (host_row hd v)
    have he : offers F univ v ∩ P = offers F P v := by ext; simp [offers,and_comm]
    have hc : (offers F univ v).card = f₀ := by
      rw [Join.offers_card,coe_univ,Set.inter_univ,hd]
    have h₁ := hlo _ hu
    have h₂ := hhi _ hu
    unfold firstParts at h₂
    rw [he,hc] at h₁ h₂
    norm_num [partsNeeded,f₀] at h₂ ⊢
    exact ⟨h₁,by omega⟩
  refine ⟨h.robust _ hs,?_,hlo,?_,hf,host_size hd hf⟩
  · intro I hi
    refine (h.expansion I hi).trans (card_le_card ?_)
    exact biUnion_subset.mpr fun v hv w hw ↦
      mem_biUnion.mpr ⟨v,hv,filter_subset_filter _ hs hw⟩
  · intro U hu
    have he := (by decide : f₀ < b).trans_le (ha.long_bank.size U hu).1
    have hh := hhi U (Or.inr hu)
    unfold firstParts partsNeeded at hh
    rw [ite_eq_right he.ne'] at hh
    change 1000 * (U ∩ P).card ≤ _
    unfold f₀ at he
    omega

theorem FirstSet.modules [Nonempty V] (h : FirstSet G A K F P) (ha : Stages G A K) :
    ∃ (D : Set (Set V)) (B : Finset V), Family G A P D ∧ D.Nonempty ∧
      (↑B : Set V) = (↑P : Set V)ᶜ \ ⋃₀ D ∧ Modules.Children G B P l₀ ∧
      ∀ i : ↥D, HasFactor (G.induce i.val) := by
  refine Quant.modules ha h.size.2 ?_ h.expansion
  intro v hv
  have hh := h.lower (A.users v) (.inr (.inr ⟨v,hv.ge,rfl⟩))
  omega

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Draw -/
section

/-!
# A random choice which still expands

The same draw treats all parts of the graph. The additional
short rows appear only at probability 0.19.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V I B C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype B] [Fintype C]
    {G : SimpleGraph V} {p ν : ℝ} {a u r d τ ρ g ℓ : ℕ}

def Accurate (p : ℝ) (S : I → Finset V) (n : I → ℕ) (P : Finset V) :=
  ∀ i, ((S i ∩ P).card : ℝ) ≤ 1.05*p*n i ∧
    ((S i).card = n i → 0.95*p*n i ≤ ((S i ∩ P).card : ℝ))

theorem Scale.sample (h : Scale p a u r d τ ρ g) (ht : Rate p ν a g ℓ)
    (hex : ∀ I : Set V, G.IsIndepSet I → r * I.ncard ≤ (neighbors G I).ncard)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary ℓ S n)
    (W : B → Finset V) (F : C → Finset V)
    (hw : ∀ i, (W i).card ≤ 340) (hf : ∀ i, (F i).card = 1080)
    (hw' : ∀ x, (testsAt W x).card ≤ 1) (hf' : ∀ x, (testsAt F x).card ≤ 1080)
    (hshort : (Nonempty B ∨ Nonempty C) → p = 0.19 ∧ ν = 0.00004 ∧ ℓ = 10^7) :
    ∃ P : Finset V, Accurate p S n P ∧ Expands G P (needed τ ρ) ∧
      (∀ i, ((W i ∩ P).card : ℝ) ≤ 2*p*340) ∧
      (∀ i, p*1080/3 ≤ ((F i ∩ P).card : ℝ)) := by
  obtain ⟨H,A,hl,hc,he⟩ := h.test_rows ht hex
  obtain ⟨P,hP,hA,hW,hF⟩ := Sampling.draw h.pos (h.prob.2.trans (by norm_num)) ht.cutoff
    ht.upper S n hS A hl hc W F hw hf hw' hf' hshort
  exact ⟨P,hP,he _ hA,hW,hF⟩

theorem Scale.sample_long (h : Scale p a u r d τ ρ g) (ht : Rate p ν a g ℓ)
    (hex : ∀ I : Set V, G.IsIndepSet I → r * I.ncard ≤ (neighbors G I).ncard)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary ℓ S n) :
    ∃ P : Finset V, Accurate p S n P ∧ Expands G P (needed τ ρ) := by
  obtain ⟨P,hP,he,_⟩ := h.sample ht hex S n hS (fun _ : Empty ↦ ∅) (fun _ : Empty ↦ ∅)
    (by simp) (by simp) (by simp [testsAt]) (by simp [testsAt]) (by simp)
  exact ⟨P,hP,he⟩

end

end Chvatal.V49.Quant

/-!
# Rows for the second selection inside the host reserve

In the graph on the selected set the two kinds of long rows
come from different factors. Including the disjoint short rows
adds just one to their combined incidence.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] {G K F : SimpleGraph V} {H : SimpleGraph W} {A : Levels V}
    {P : Finset V} {e : W ↪ V} {S : I → Finset W}

def outerRows (e : W ↪ V) (P : Finset V) (F : SimpleGraph V) (H : SimpleGraph W) :
    W ⊕ V → Finset W :=
  Sum.elim (offers H univ) (fun v ↦ part e (offers F P v))

lemma factor_to (hd : ∀ x, (F.neighborSet x).ncard = f₀) (P : Finset V) (x : V) :
    (testsAt (offers F P) x).card ≤ f₀ := by
  refine (card_le_card ?_).trans (factor_at hd x)
  exact fun _ hx ↦ mem_filter.mpr ⟨mem_univ _,filter_subset_filter _
    (subset_univ P) (mem_filter.mp hx).2⟩

lemma outer_load (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (hf : ∀ x, (H.neighborSet x).ncard = f₀) (e : W ↪ V) (P : Finset V) (x : W) :
    (testsAt (outerRows e P F H) x).card ≤ 2*f₀ := by
  rw [two_mul]
  exact sum_load _ _ (factor_at hf) (pull_load e _ (factor_to hd P)) x

omit [DecidableEq W] in
lemma FirstSet.long (h : FirstSet G A K F P) (he : scope e = P)
    (hf : ∀ x, (H.neighborSet x).ncard = f₀) (i : W ⊕ V) :
    10^7 ≤ (outerRows e P F H i).card := by
  cases i with
  | inl i =>
    change 10^7 ≤ (offers H univ i).card
    rw [Join.offers_card,coe_univ,Set.inter_univ,hf]
    decide
  | inr i =>
    change 10^7 ≤ (part e (offers F P i)).card
    rw [pull_count (by rw [he]; exact filter_subset _ _)]
    have hh := (h.host i).1
    unfold f₀ at hh
    omega

lemma FirstSet.outer_ordinary (h : FirstSet G A K F P) (he : scope e = P)
    (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (hf : ∀ x, (H.neighborSet x).ncard = f₀) :
    Ordinary (10^7) (outerRows e P F H) (fun i ↦ (outerRows e P F H i).card) :=
  ordinary_of_total (h.long he hf) (by decide : 2*f₀ ≤ (10^7)^4) (outer_load hd hf e P)

lemma outer_partitions (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (hf : ∀ x, (H.neighborSet x).ncard = f₀) (e : W ↪ V) (P : Finset V)
    (hs : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (hn : ∀ i, (S i).card = 340) :
    ∃ L : Set (Set W), (∀ x, {y | Join.Together L x y}.ncard ≤ dOuter) ∧
      (∀ i, Controls L (outerRows e P F H i) (partsNeeded (outerRows e P F H i).card 11)) ∧
      ∀ i, Controls L (S i) 31 := by
  obtain ⟨L,hl,hc⟩ := indexed_cuts (by decide : 0 < 11)
    (sum_load _ _ (outer_load hd hf e P) (reserve_load hs))
  refine ⟨L,fun x ↦ (hl x).trans (by decide),fun i ↦ hc (.inl i),?_⟩
  intro i
  have hh : Controls L (S i) (partsNeeded (S i).card 11) := hc (.inr i)
  rw [hn] at hh
  exact hh

end

end Chvatal.V49.Quant

/-!
# Removing the two endpoints from the second host draw

After deleting the marked pair, the linking graph still has
toughness 49999. A reserve list has at least 146 vertices
available outside it. Long lists have room on both sides.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {U Y M : Finset V}

def SideCounts (U Y M : Finset V) :=
  (180*U.card ≤ 1000*(U ∩ (Y \ M)).card ∧
    1000*(U ∩ (Y \ M)).card ≤ 382*U.card) ∧
  (618*U.card ≤ 1000*(U \ (Y ∪ M)).card ∧
    1000*(U \ (Y ∪ M)).card ≤ 820*U.card)

lemma outer_sides (hm : M.card ≤ 2) (hu : 10^7 ≤ U.card)
    (hl : 0.95 * pInner * U.card ≤ ((U ∩ Y).card : ℝ))
    (hh : ((U ∩ Y).card : ℝ) ≤ 1.05 * pInner * U.card + 2 * partsNeeded U.card 11) :
    SideCounts U Y M := by
  unfold pInner at hl hh
  have ha : 1805 * U.card ≤ 10000 * (U ∩ Y).card := by
    have hc : 1805 * (U.card : ℝ) ≤ 10000 * (U ∩ Y).card := by linarith only [hl]
    exact_mod_cast hc
  have hb : 10000 * (U ∩ Y).card ≤ 1995 * U.card + 20000 * partsNeeded U.card 11 := by
    have hc : 10000 * ((U ∩ Y).card : ℝ) ≤ 1995 * U.card + 20000 * partsNeeded U.card 11 := by
      linarith only [hh]
    exact_mod_cast hc
  have h₁ : U ∩ (Y \ M) = (U ∩ Y) \ M := by ext; simp [and_assoc]
  have h₂ : U \ (Y ∪ M) = (U \ Y) \ M := by ext; simp [and_assoc]
  have h₃ := card_sdiff_add_card_inter (U ∩ Y) M
  have h₄ := card_sdiff_add_card_inter (U \ Y) M
  have h₅ := card_sdiff_add_card_inter U Y
  have h₆ : ((U ∩ Y) ∩ M).card ≤ 2 := (card_le_card inter_subset_right).trans hm
  have h₇ : ((U \ Y) ∩ M).card ≤ 2 := (card_le_card inter_subset_right).trans hm
  unfold SideCounts
  rw [h₁,h₂]
  unfold partsNeeded at hb
  omega

lemma left_over (hm : M.card ≤ 2) (hu : U.card = l₀)
    (hh : ((U ∩ Y).card : ℝ) ≤ 2 * pInner * 340 + 2 * 31) : 146 ≤ (U \ (Y ∪ M)).card := by
  have hc : (U ∩ Y).card ≤ 130 + 62 := by
    have hd : ((U ∩ Y).card : ℝ) ≤ 130 + 62 := by unfold pInner at hh; linarith
    exact_mod_cast hd
  have he : U ∩ (Y ∪ M) ⊆ (U ∩ Y) ∪ M := by
    intro x hx
    obtain ⟨hu',hx⟩ := mem_inter.mp hx
    exact mem_union.mpr ((mem_union.mp hx).imp_left fun hy ↦ mem_inter.mpr ⟨hu',hy⟩)
  have he' := (card_le_card he).trans (card_union_le _ _)
  have hh' := card_sdiff_add_card_inter U (Y ∪ M)
  unfold l₀ at hu
  omega

lemma remaining_inner (hu : U.card = l₀)
    (hh : ((U ∩ Y).card : ℝ) ≤ 4 * pInner * 340 + 2 * 31) :
    17 ≤ (U \ Y).card := by
  have hc : (U ∩ Y).card ≤ 323 := by
    have hd : ((U ∩ Y).card : ℝ) ≤ 323 := by unfold pInner at hh; linarith
    exact_mod_cast hd
  have hh' := card_sdiff_add_card_inter U Y
  unfold l₀ at hu
  omega

variable [Fintype V] {G : SimpleGraph V}

lemma outer_tough (hm : M.card ≤ 2) (ht : Tough (G.induce (↑Y : Set V)) τ') :
    Tough (G.induce (↑(Y \ M) : Set V)) 49999 :=
  tough_sdiff hm (by decide) ht

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Rare -/
section

/-!
# Extra lists in the rare draws

For a list of original length n only the intersection with the
current graph is sampled. The threshold is n/2000 regardless
of that intersection. Using the larger of n and the cutoff as
the test length gives enough decay and sparse incidence.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

def rareRate : ℝ := 10/(k:ℝ)^3
def rareMin := 10^3*k^3
def rareLength (n : ℕ) := max rareMin n

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {p : ℝ}
    {S : Finset V} {n : ℕ}

def added (S : Finset V) (n : ℕ) := {u : V → Bool | (n:ℝ)/2000 < (selected S u).card}

omit [Fintype V] [DecidableEq V] in
lemma added_depends (S : Finset V) (n : ℕ) : Depends (added S n) S := by
  intro u v he
  simp only [added,Set.mem_ofPred_eq,selected_eq S he]

lemma rare_upper (hp : 0 < p) (hp' : p ≤ 1) (hr : p ≤ 1/6000) (hs : S.card ≤ n) :
    (coins V hp hp').law.prob (added S n) ≤ Real.exp (-(n:ℝ)/12000) := by
  have he : Real.exp (1 / 3) ≤ 3 / 2 := by
    have hh := Real.add_one_le_exp (-(1 / 3))
    rw [Real.exp_neg] at hh
    have h' : (2 : ℝ) / 3 ≤ (Real.exp (1 / 3))⁻¹ := by linarith
    rw [← one_div,le_div_iff₀ (Real.exp_pos (1 / 3))] at h'
    linarith
  refine ((coins V hp hp').tilted_bound (toss S)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (1/3) (n/6000) _ ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro u hu
    rw [Join.Sample.total]
    change (n:ℝ)/2000 < (selected S u).card at hu
    linarith only [hu]
  · rw [Join.Sample.mean]
    have hc : (S.card:ℝ) ≤ n := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg hp.le (Nat.cast_nonneg S.card)),
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg S.card),hc]

lemma rare_decay (hn : f₀ ≤ n) :
    -(n:ℝ)/12000 ≤ -2 * rareRate * rareLength n := by
  unfold rareLength
  rw [Nat.cast_max]
  have h : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
  rcases max_choice (rareMin:ℝ) n with he|he <;>
    rw [he] <;> norm_num [rareRate,rareMin,k,f₀] <;> linarith only [h,Nat.cast_nonneg (α := ℝ) n]

lemma rare_bound (hp : 0 < pPlus) (hp' : pPlus ≤ 1) (hn : f₀ ≤ n) (hs : S.card ≤ n) :
    (coins V hp hp').law.prob (added S n) ≤ Real.exp (-2 * rareRate * rareLength n) :=
  (rare_upper hp hp' (by norm_num [pPlus,k]) hs).trans (Real.exp_le_exp.mpr (rare_decay hn))

omit [Fintype V] in
lemma rare_incidence {X : I → Finset V} {N : I → ℕ}
    (hc : ∀ x, (testsAt X x).card ≤ 4*f) (x : V) (r : ℕ) :
    ((tests X (fun i ↦ rareLength (N i)) x r).card : ℝ) ≤ Real.exp (rareRate*r/4) := by
  let T := tests X (fun i ↦ rareLength (N i)) x r
  by_cases hn : T.Nonempty
  case neg =>
    change (T.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le
  obtain ⟨i,hi⟩ := hn
  have hr : rareMin ≤ r := (le_max_left _ _).trans_eq (mem_filter.mp hi).2
  have h₀ : 4*f ≤ 2 * rareMin^4 := by decide
  have h₁ : T.card ≤ 4*f := (card_le_card (filter_subset _ _)).trans (hc x)
  refine le_trans ?_ (plus_rate.cutoff.polynomial hr)
  exact_mod_cast h₁.trans
    (h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)))

end

end Chvatal.V49.Quant

/-!
# The two rare draws inside the higher modules

Both draws respect the longer tests from the host. The second
also retains the required fraction of every matching in the
component estimates.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V I J K : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [Fintype K]
    {G : SimpleGraph V} {X : K → Finset V} {N : K → ℕ}

structure Additional (X : K → Finset V) (N : K → ℕ) : Prop where
  size : ∀ i, (X i).card ≤ N i
  long : ∀ i, f₀ ≤ N i
  incidence : ∀ x, (testsAt X x).card ≤ 4*f

omit [Fintype V] in
lemma Additional.limit (h : Additional X N) (i : K) :
    (X i).card ≤ 2*rareLength (N i) :=
  ((h.size i).trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_left _ (by decide))

lemma rare_first (hex : ∀ I : Set V, G.IsIndepSet I → t₂ * I.ncard ≤ (neighbors G I).ncard)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary rareMin S n) (h : Additional X N) :
    ∃ P : Finset V, Accurate pPlus S n P ∧ Expands G P (needed τPlus ρPlus) ∧
      ∀ i, ((X i ∩ P).card : ℝ) ≤ (N i : ℝ) / 2000 := by
  obtain ⟨H,A,hl,hc,he⟩ := plus_scale.test_rows plus_rate hex
  obtain ⟨u,hP,hA,hX⟩ := Sampling.draw_extra plus_scale.pos (plus_scale.prob.2.trans (by norm_num))
    plus_rate.cutoff plus_rate.upper S n hS A hl hc
    X (fun i ↦ rareLength (N i)) (fun i ↦ added (X i) (N i))
    (fun _ ↦ added_depends _ _) (fun i ↦ le_max_left _ _) h.limit
    (fun i ↦ rare_bound _ _ (h.long i) (h.size i)) (rare_incidence h.incidence)
  refine ⟨_,hP,he _ hA,?_⟩
  intro i
  rw [selected_inter]
  exact le_of_not_gt (hX i)

lemma rare_second (S : I → Finset V) (n : I → ℕ) (hS : Ordinary rareMin S n)
    (M : J → Finset (V × V)) (hm : ∀ j, Matching (M j)) (hl : ∀ j, rareMin ≤ (M j).card)
    (hc : ∀ x r, ((tests (fun j ↦ support (M j)) (fun j ↦ (M j).card) x r).card : ℝ)
      ≤ Real.exp (rareRate*r/4)) (h : Additional X N) :
    ∃ P : Finset V, (∀ i, ((S i ∩ P).card : ℝ) ≤ 1.05*pPlus*n i) ∧
      (∀ j, pPlus^2/2*(M j).card ≤ ((retain (M j) P).card : ℝ)) ∧
      ∀ i, ((X i ∩ P).card : ℝ) ≤ (N i : ℝ) / 2000 := by
  have hh : 16*rareRate ≤ pPlus^2 := by norm_num [rareRate,pPlus,k]
  obtain ⟨u,hP,hM,hX⟩ := Sampling.second_extra plus_scale.pos (plus_scale.prob.2.trans (by norm_num))
    plus_rate.cutoff plus_rate.upper hh S n hS M hm hl hc
    X (fun i ↦ rareLength (N i)) (fun i ↦ added (X i) (N i))
    (fun _ ↦ added_depends _ _) (fun i ↦ le_max_left _ _) h.limit
    (fun i ↦ rare_bound _ _ (h.long i) (h.size i)) (rare_incidence h.incidence)
  refine ⟨_,hP,hM,?_⟩
  intro i
  rw [selected_inter]
  exact le_of_not_gt (hX i)

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.RareLists -/
section

/-!
# Disjoint lists in the first level

Hall's theorem supplies the lists for the initial sample. When joining
the partitions we protect these lists, the original factor neighborhoods
and the additional rows together. Parts of size at most 5000 leave room
for rounding up the number of parts even on a restricted row.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open Chvatal.Join (Together ToughOn offers_card)
open scoped Classical

variable {V I B : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Fintype B]
    {G F K : SimpleGraph V} {P E S : Finset V} {J : V → Finset V}
    {X : I → Finset V} {N : I → ℕ} {L : Set (Set V)} {n : ℕ}

def initialQuota := 39 * Λ / 10
def retainedQuota := 19 * Λ / 5

lemma initial_lists (hd : ∀ x, (K.neighborSet x).ncard = t₂)
    (hi : ∀ x, (offers K P x).card ≤ 4875) :
    Modules.Children K P (univ \ P) initialQuota := by
  apply children
  intro X hx
  refine degree_hall (F := K) (f := 1) (a := (t₂ : ℝ) - 4875) (d := 4875)
    (by decide) (by norm_num) (by norm_num [initialQuota,Λ,t₂]) ?_ ?_ hx
  · intro x _
    have he : offers K univ x ⊆ offers K P x ∪ offers K (univ \ P) x := by
      intro y hy
      obtain ⟨hu,ha⟩ := mem_filter.mp hy
      by_cases h : y ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨h,ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,h⟩,ha⟩)
    have hh := (card_le_card he).trans (card_union_le _ _)
    rw [offers_card,coe_univ,Set.inter_univ,hd] at hh
    rw [Nat.cast_one,mul_one,sub_le_iff_le_add]
    exact_mod_cast (show t₂ ≤ (offers K (univ \ P) x).card + 4875 by
      have := hi x
      omega)
  · intro y _
    rw [Nat.cast_one,mul_one]
    exact_mod_cast hi y

lemma rare_cuts (h : Additional X N) (hd : ∀ x, (F.neighborSet x).ncard = f)
    (hj : (↑P : Set V).PairwiseDisjoint J) :
    ∃ L : Set (Set V), (∀ x, {y | Together L x y}.ncard ≤ 40000*f) ∧
      (∀ i, Controls L (X i) (partsNeeded (X i).card 5000)) ∧
      (∀ v, Controls L (offers F univ v) (partsNeeded (offers F univ v).card 5000)) ∧
      ∀ v ∈ P, Controls L (J v) (partsNeeded (J v).card 5000) := by
  have hp : Pairwise fun i j : ↥P ↦ Disjoint (J i.val) (J j.val) :=
    fun i j hne ↦ hj i.property j.property (fun e ↦ hne (Subtype.ext e))
  obtain ⟨L,hl,hc⟩ := indexed_cuts (by decide : 0 < 5000)
    (sum_load _ _ (sum_load _ _ h.incidence (factor_at hd))
      (reserve_load (S := fun i : ↥P ↦ J i.val) hp))
  exact ⟨L,fun x ↦ (hl x).trans (by decide),fun i ↦ hc (.inl (.inl i)),
    fun v ↦ hc (.inl (.inr v)),fun v hv ↦ hc (.inr ⟨v,hv⟩)⟩

omit [Fintype V] in
lemma Controls.rare_gain (h : Controls L S (partsNeeded S.card 5000))
    (hl : ∀ W ∈ L, ((↑E : Set V) ∩ W).ncard ≤ 2)
    (hs : S.card ≤ n) (hn : f₀ ≤ n) :
    2000 * (S ∩ E).card ≤ n := by
  have hh := h ∅ E (fun W hw ↦ (hl W hw).trans (Nat.le_add_left _ _))
  rw [inter_empty,card_empty] at hh
  unfold partsNeeded at hh
  unfold f₀ at hn
  omega

omit [Fintype V] in
lemma Controls.rare_total (h : Controls L S (partsNeeded S.card 5000))
    (hl : ∀ W ∈ L, ((↑E : Set V) ∩ W).ncard ≤ 2)
    (hs : S.card ≤ n) (hn : f₀ ≤ n) (hp : 2000 * (S ∩ P).card ≤ n) :
    1000 * (S ∩ (P ∪ E)).card ≤ n := by
  rw [inter_union_distrib_left]
  have := h.rare_gain hl hs hn
  have := card_union_le (S ∩ P) (S ∩ E)
  omega

lemma keep_lists (hj : (↑P : Set V).PairwiseDisjoint J)
    (hsize : ∀ v ∈ P, (J v).card = initialQuota ∧ J v ⊆ offers K (univ \ P) v)
    (hc : ∀ v ∈ P, Controls L (J v) (partsNeeded (J v).card 5000))
    (hl : ∀ W ∈ L, ((↑E : Set V) ∩ W).ncard ≤ 2) :
    Modules.Children K P (univ \ (P ∪ E)) retainedQuota := by
  have enough (v) (hv : v ∈ P) : retainedQuota ≤ (J v \ E).card := by
    have hh := (hc v hv).rare_gain hl (hsize v hv).1.le (by decide)
    have he := card_sdiff_add_card_inter (J v) E
    rw [(hsize v hv).1] at he
    unfold initialQuota retainedQuota Λ at *
    omega
  choose! M hm hs using fun v hv ↦ exists_subset_card_eq (enough v hv)
  refine ⟨M, fun _ hx _ hy hn ↦ (hj hx hy hn).mono
    ((hm _ hx).trans sdiff_subset) ((hm _ hy).trans sdiff_subset),?_⟩
  intro v hv
  refine ⟨hs v hv,?_⟩
  intro w hw
  obtain ⟨hw,he⟩ := mem_sdiff.mp (hm v hv hw)
  obtain ⟨hu,ha⟩ := mem_filter.mp ((hsize v hv).2 hw)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h ↦
    (mem_union.mp h).elim (mem_sdiff.mp hu).2 he⟩,ha⟩

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.RareParity -/
section

/-!
# Removing at most one vertex per graph

A cut into at least two components can pay for one extra deletion
from the difference between toughness 5/2 and toughness 2.
The choice of the deleted vertex is independent in every graph.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph ShortTrees Join.Sample
open Chvatal.Join (ToughOn)
open scoped Classical

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {U Y : Finset V}

lemma trim_tough (ht : ToughOn G U (5 / 2)) (hy : Y ⊆ U) (hsize : U.card ≤ Y.card + 1) :
    Tough (G.induce (↑Y : Set V)) 2 := by
  intro S hs
  let A := (↑U : Set V)
  let B := (↑Y : Set V)
  let e : B ↪ A := ⟨fun x ↦ ⟨x.val,hy x.property⟩,
    fun _ _ he ↦ Subtype.ext (congrArg (fun z : A ↦ z.val) he)⟩
  let T := {x : A | x.val ∉ Y} ∪ (e '' S)
  have hc : T.ncard ≤ 1 + S.ncard := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ Set.ncard_image_le)
    have hd : (↑(U \ Y) : Set V).ncard ≤ 1 := by
      rw [Set.ncard_coe_finset,card_sdiff_of_subset hy]
      omega
    exact (Set.ncard_le_ncard_of_injOn Subtype.val
      (fun z hz ↦ mem_sdiff.mpr ⟨z.property,hz⟩) Subtype.val_injective.injOn).trans hd
  let a (x : ↥(Tᶜ : Set A)) : B :=
    ⟨x.val.val,of_not_not fun h ↦ x.property (.inl h)⟩
  let φ : (G.induce A).induce Tᶜ →g (G.induce B).induce Sᶜ :=
    ⟨fun x ↦ ⟨a x,fun hh ↦ x.property (.inr ⟨a x,hh,rfl⟩)⟩,fun h ↦ h⟩
  have sur : Function.Surjective (ConnectedComponent.map φ) := by
    intro z
    obtain ⟨y,rfl⟩ := z.exists_rep
    have hh : e y.val ∉ T := by
      rintro (hd|⟨u,hu,hu'⟩)
      · exact hd y.val.property
      · exact y.property (e.injective hu' ▸ hu)
    exact ⟨((G.induce A).induce Tᶜ).connectedComponentMk ⟨e y.val,hh⟩,rfl⟩
  have hle := Nat.card_le_card_of_surjective _ sur
  have hm := ht T (hs.trans hle)
  have hbound : 5 * Nat.card ((G.induce A).induce Tᶜ).ConnectedComponent ≤ 2 * T.ncard := by
    have hr : 5 * (Nat.card ((G.induce A).induce Tᶜ).ConnectedComponent : ℝ) ≤
        2 * T.ncard := by linarith only [hm]
    exact_mod_cast hr
  change 2 ≤ Nat.card ((G.induce B).induce Sᶜ).ConnectedComponent at hs
  change 2 * Nat.card ((G.induce B).induce Sᶜ).ConnectedComponent ≤ _
  omega

omit [Fintype V] in
lemma trim_expansion (hex : Expands G U 1274) (hy : Y ⊆ U) (hsize : U.card ≤ Y.card + 1) :
    Expands G Y 4 := by
  intro I hi
  rcases I.eq_empty_or_nonempty with rfl|hn
  · simp
  have hc := card_pos.mpr hn
  have he : I.biUnion (offers G U) ⊆ I.biUnion (offers G Y) ∪ (U \ Y) := by
    intro x hx
    obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hu,ha⟩ := mem_filter.mp hx
    by_cases h : x ∈ Y
    · exact mem_union_left _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨h,ha⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,h⟩)
  have hh := (hex _ hi).trans ((card_le_card he).trans (card_union_le _ _))
  rw [card_sdiff_of_subset hy] at hh
  omega

omit [Fintype V] in
lemma positive_of_expansion (hne : Nonempty V) (hex : Expands G Y 4) : 0 < Y.card := by
  obtain ⟨x⟩ := hne
  have hi : G.IsIndepSet (↑({x} : Finset V) : Set V) := by
    rw [coe_singleton]
    exact G.isIndepSet_iff.mpr (by simp)
  have h := (hex _ hi).trans (card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _))
  rw [card_singleton] at h
  omega

variable {B : Type*} [Fintype B] {Z : B → Type u} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V}

theorem trim_parts (hp : Parts G e) (hne : ∀ i, Nonempty (Z i)) (hex : Expands G U 1274)
    (ht : ∀ i, ToughOn G (U ∩ scope (e i)) (5 / 2)) :
    ∃ Y ⊆ U, Good G e Y 2 4 ∧
      ∀ i, 0 < (part (e i) Y).card ∧ Even (part (e i) Y).card := by
  have trim (W : Finset V) : ∃ T ⊆ W, W.card ≤ T.card + 1 ∧ Even T.card := by
    obtain ⟨T,hs,he⟩ := exists_subset_card_eq (Nat.sub_le W.card (W.card % 2))
    exact ⟨T,hs,by omega,by rw [Nat.even_iff]; omega⟩
  choose T hsub hsize heven using fun i ↦ trim (U ∩ scope (e i))
  let Y := univ.biUnion T
  have hy : Y ⊆ U := biUnion_subset.mpr fun i _ ↦ (hsub i).trans inter_subset_left
  have eq (i : B) : Y ∩ scope (e i) = T i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      by_cases he : j = i
      · exact he ▸ hj
      · exact (disjoint_left.mp (hp.separate j i he) (mem_inter.mp (hsub j hj)).2 hx').elim
    · exact fun _ hx ↦ mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,
        (mem_inter.mp (hsub i hx)).2⟩
  have size (i : B) (S : Finset V) : (part (e i) S).card = (S ∩ scope (e i)).card := by
    rw [← part_image,card_image_of_injective _ (e i).injective]
  have hx (i : B) : Expands (G.comap (e i)) (part (e i) Y) 4 := by
    refine trim_expansion (hp.local_expansion hex i) (part_mono _ hy) ?_
    rw [size,size,eq]
    exact hsize i
  refine ⟨Y,hy,fun i ↦ ⟨part_tough _ _ ?_,hx i⟩,fun i ↦
    ⟨positive_of_expansion (hne i) (hx i),?_⟩⟩
  · rw [eq]
    exact trim_tough (ht i) (hsub i) (hsize i)
  · rw [size,eq]
    exact heven i

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.RareChoice -/
section

/-!
# Deterministic completion of the second rare choice

A sample in the disjoint union gives a positive even set in each graph.
The two families of neighbor lists are separately disjoint. The upper
bounds apply in the disjoint union, so one additional row may meet many
graphs.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

universe u

variable {V : Type u} {I B : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Fintype B]
    {G F K : SimpleGraph V} {P E Y : Finset V} {m : ℕ}
    {X : I → Finset V} {N : I → ℕ} {Z : B → Type u}
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]

structure RareChoice (G F : SimpleGraph V) (e : ∀ i, Z i ↪ V)
    (X : I → Finset V) (N : I → ℕ) (Y : Finset V) : Prop where
  good : Good G e Y 2 4
  size : ∀ i, 0 < (part (e i) Y).card ∧ Even (part (e i) Y).card
  factor : ∀ x, 1000 * (offers F Y x).card ≤ f
  rows : ∀ i, 1000 * (X i ∩ Y).card ≤ N i
  lists : ∃ A D : Finset V, Y = A ∪ D ∧ Disjoint A D ∧
    Modules.Children G A (univ \ Y) retainedQuota ∧
    Modules.Children G D (univ \ Y) (28 * Λ)

lemma restrict_lists (hk : K ≤ G) (hy : Y ⊆ E)
    (h : Modules.Children K P (univ \ E) m) :
    Modules.Children G (P ∩ Y) (univ \ Y) m := by
  obtain ⟨J,hd,hj⟩ := h
  refine ⟨J,fun _ hx _ hy ↦ hd (mem_inter.mp hx).1 (mem_inter.mp hy).1,?_⟩
  intro x hx
  obtain ⟨hs,he⟩ := hj _ (mem_inter.mp hx).1
  refine ⟨hs,?_⟩
  intro y hmem
  obtain ⟨hu,ha⟩ := mem_filter.mp (he hmem)
  exact mem_filter.mpr ⟨sdiff_subset_sdiff (Subset.refl _) hy hu,hk ha⟩

theorem rare_choice (h : Additional X N) (e : ∀ i, Z i ↪ V)
    (hp : Parts G e) (hne : ∀ i, Nonempty (Z i)) (ht : ∀ i, Tough (G.comap (e i)) t₂)
    (hk : K ≤ G) (hF : ∀ x, (F.neighborSet x).ncard = f)
    (hK : ∀ x, (K.neighborSet x).ncard = t₂) (hex : Expands G P 1274)
    (hinc : ∀ x, 1365 ≤ (offers K P x).card ∧ (offers K P x).card ≤ 4875)
    (hf : ∀ x, 2000 * (offers F P x).card ≤ f) (hx : ∀ i, 2000 * (X i ∩ P).card ≤ N i) :
    ∃ Y : Finset V, RareChoice G F e X N Y := by
  obtain ⟨J,hj,hsize⟩ := initial_lists hK (fun x ↦ (hinc x).2)
  obtain ⟨L,hl,hrows,hfac,hgift⟩ := rare_cuts h hF hj
  obtain ⟨E,M,hd,hm,hgain,htough⟩ := rare_paths (fun i ↦ scope (e i)) hex
    (fun i ↦ ⟨_,in_scope (e i) (Classical.choice (hne i))⟩) hp.separate hp.closed
    hk hK hinc (fun i ↦ scope_tough _ (ht i)) hl
  have he : Expands G (P ∪ E) 1274 := by
    intro I hi
    refine (hex _ hi).trans (card_le_card ?_)
    exact biUnion_subset.mpr fun x hx _ hy ↦
      mem_biUnion.mpr ⟨x,hx,filter_subset_filter _ subset_union_left hy⟩
  obtain ⟨Y,hy,hgood,heven⟩ := trim_parts hp hne he (htough _ (Subset.refl _))
  refine ⟨Y,hgood,heven,?_,?_,P ∩ Y,E ∩ Y,?_,hd.symm.mono inter_subset_left inter_subset_left,
    restrict_lists hk hy (keep_lists hj hsize hgift hgain),
    restrict_lists hk hy ⟨M,hm.separate,fun x hx ↦ ⟨hm.size x hx,hm.eligible x hx⟩⟩⟩
  · intro x
    have eq (S : Finset V) : offers F univ x ∩ S = offers F S x := by
      ext; simp [offers,and_comm]
    have hs : (offers F univ x).card ≤ f := by
      rw [Join.offers_card,coe_univ,Set.inter_univ,hF]
    rw [← eq Y]
    exact (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hy))).trans
      ((hfac x).rare_total hgain hs (by decide) (by rw [eq]; exact hf x))
  · intro i
    exact (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hy))).trans
      ((hrows i).rare_total hgain (h.size i) (h.long i) (hx i))
  · rw [← union_inter_distrib_right,inter_eq_right.mpr hy]

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Across -/
section

/-!
# Expansion across selected subgraphs

Expansion for independent sets can be inherited by the induced
graph on the selected set. It can also be summed on a disjoint
union by using disjoint subsets of the neighbor sets.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V B : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    {Z : B → Type*} [∀ i, Fintype (Z i)] {e : ∀ i, Z i ↪ V}

lemma across [Fintype B] [Finite V] (h : Parts G e)
    (ht : ∀ i, ∀ I, (G.comap (e i)).IsIndepSet I →
      t * I.ncard ≤ (neighbors (G.comap (e i)) I).ncard)
    (I : Set V) (hi : G.IsIndepSet I) : t * I.ncard ≤ (neighbors G I).ncard := by
  let J := fun i ↦ (e i) ⁻¹' I
  let A (i : B) := ((e i) '' J i).toFinite.toFinset
  let N (i : B) := ((e i) '' neighbors (G.comap (e i)) (J i)).toFinite.toFinset
  have hh (i : B) : t * (A i).card ≤ (N i).card := by
    have hj : (G.comap (e i)).IsIndepSet (J i) := by
      apply (G.comap (e i)).isIndepSet_iff.mpr
      intro x hx y hy hne he
      exact G.isIndepSet_iff.mp hi hx hy ((e i).injective.ne hne) he
    have ha : (↑(A i) : Set V) = (e i) '' J i := Set.Finite.coe_toFinset _
    have hn : (↑(N i) : Set V) = (e i) '' neighbors (G.comap (e i)) (J i) :=
      Set.Finite.coe_toFinset _
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ha, hn,
      Set.ncard_image_of_injective _ (e i).injective, Set.ncard_image_of_injective _ (e i).injective]
    exact ht i _ hj
  have hsub : I ⊆ (↑(univ.biUnion A) : Set V) := by
    intro x hx
    obtain ⟨i, hi⟩ := h.cover x
    obtain ⟨y, rfl⟩ := mem_scope.mp hi
    exact mem_biUnion.mpr ⟨i, mem_univ _, (Set.Finite.mem_toFinset _).mpr ⟨y, hx, rfl⟩⟩
  have h₁ := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h₁
  have hdis : (↑(univ : Finset B) : Set B).PairwiseDisjoint N := by
    intro i _ j _ hn
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y, _, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    obtain ⟨z, _, he⟩ := (Set.Finite.mem_toFinset _).mp hx'
    exact disjoint_left.mp (h.separate i j hn) (in_scope (e i) y) (mem_scope.mpr ⟨z, he⟩)
  have h₂ : (↑(univ.biUnion N) : Set V) ⊆ neighbors G I := by
    intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    obtain ⟨y, ⟨z, hz, he⟩, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact ⟨e i z, hz, he⟩
  refine (Nat.mul_le_mul_left _ (h₁.trans card_biUnion_le)).trans ?_
  apply le_trans _ (Set.ncard_le_ncard h₂)
  rw [Set.ncard_coe_finset, card_biUnion hdis, mul_sum]
  exact sum_le_sum (fun i _ ↦ hh i)

variable [Fintype V] {P : Finset V}

lemma at_least (h : Expands G P t) (I : Set V) (hi : G.IsIndepSet I) :
    t * I.ncard ≤ (neighbors G I).ncard := by
  have hh := h I.toFinset (by rwa [Set.coe_toFinset])
  have hs : (↑(I.toFinset.biUnion (offers G P)) : Set V) ⊆ neighbors G I := by
    intro x hx
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
    exact ⟨y,Set.mem_toFinset.mp hy,(mem_filter.mp hx).2⟩
  rw [← Set.ncard_coe_finset,← Set.ncard_coe_finset,Set.coe_toFinset] at hh
  exact hh.trans (Set.ncard_le_ncard hs)

omit [Fintype V] in
lemma inherited (h : Expands G P t)
    (I : Set ↥(↑P : Set V)) (hi : (G.induce (↑P : Set V)).IsIndepSet I) :
    t * I.ncard ≤ (neighbors (G.induce (↑P : Set V)) I).ncard :=
  at_least (expands_induced h) I hi

lemma inherited_across [Fintype B] (h : Parts G e) [∀ i, DecidableEq (Z i)]
    (hex : ∀ i, Expands (G.comap (e i)) univ t)
    (I : Set V) (hi : G.IsIndepSet I) : t * I.ncard ≤ (neighbors G I).ncard :=
  across h (fun i ↦ at_least (hex i)) I hi

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.RareFamily -/
section

/-!
# The hypotheses of the first-level selection

The given factor is used to bound the number of selected neighbors.
We build another regular factor of degree equal to the full toughness
for the short paths and the two families of lists.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

universe u

variable {V : Type u} {I B : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Fintype B]
    {G F : SimpleGraph V} {P Y : Finset V} {m : ℕ}
    {X : I → Finset V} {N : I → ℕ} {Z : B → Type u}
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V}

omit [Fintype B] [∀ i, DecidableEq (Z i)] in
lemma factor_union (hp : Parts G e)
    (h : ∀ i, ∃ K ≤ G.comap (e i), ∀ x, (K.neighborSet x).ncard = m) :
    ∃ K ≤ G, ∀ x, (K.neighborSet x).ncard = m := by
  choose D hs hd using h
  let K : SimpleGraph V :=
    { Adj := fun v w ↦ ∃ i x y, (D i).Adj x y ∧ e i x = v ∧ e i y = w
      symm := ⟨by
        rintro _ _ ⟨i,x,y,ha,rfl,rfl⟩
        exact ⟨i,y,x,ha.symm,rfl,rfl⟩⟩
      loopless := ⟨by
        rintro _ ⟨i,x,y,ha,rfl,he⟩
        exact ha.ne ((e i).injective he.symm)⟩ }
  have hk : K ≤ G := by
    rintro _ _ ⟨i,x,y,ha,rfl,rfl⟩
    exact hs i ha
  have he (i : B) : K.comap (e i) = D i := by
    ext x y
    constructor
    · rintro ⟨j,a,b,ha,hx,hy⟩
      have hh : j = i := by
        by_contra hn
        exact disjoint_left.mp (hp.separate j i hn) (in_scope (e j) a)
          (mem_scope.mpr ⟨x,hx.symm⟩)
      subst j
      rwa [← (e i).injective hx,← (e i).injective hy]
    · exact fun ha ↦ ⟨i,x,y,ha,rfl,rfl⟩
  refine ⟨K,hk,?_⟩
  intro v
  obtain ⟨i,hi⟩ := hp.cover v
  obtain ⟨x,rfl⟩ := mem_scope.mp hi
  rw [← hp.degree_all hk,he,hd]

omit [∀ i, DecidableEq (Z i)] in
theorem rare_inputs (hp : Parts G e) (ht : ∀ i, Tough (G.comap (e i)) t₂)
    (hn : ∀ i, m₀ ≤ Nat.card (Z i)) :
    (∀ i, Nonempty (Z i)) ∧
    (∀ S : Set V, G.IsIndepSet S → t₂ * S.ncard ≤ (neighbors G S).ncard) ∧
    ∃ K ≤ G, ∀ x, (K.neighborSet x).ncard = t₂ :=
  ⟨fun i ↦ (Nat.card_pos_iff.mp ((by decide : 0 < m₀).trans_le (hn i))).1,
    across hp (fun i _ hi ↦ V49.Factor.expand (ht i) (hn i) hi),
    factor_union hp (fun i ↦ (module_factors (ht i) (hn i)).2)⟩

omit [Fintype B] in
lemma local_lists (hp : Parts G e) (h : Modules.Children G P (univ \ Y) m) (i : B) :
    Modules.Children (G.comap (e i)) (part (e i) P) (univ \ part (e i) Y) m := by
  obtain ⟨J,hd,hj⟩ := h
  refine ⟨fun v ↦ part (e i) (J (e i v)),?_,?_⟩
  · intro x hx y hy hn
    have hh := hd (mem_part.mp hx) (mem_part.mp hy) ((e i).injective.ne hn)
    exact disjoint_left.mpr fun _ hv hv' ↦
      disjoint_left.mp hh (mem_part.mp hv) (mem_part.mp hv')
  · intro x hx
    obtain ⟨hs,he⟩ := hj _ (mem_part.mp hx)
    have hscope : J (e i x) ⊆ scope (e i) :=
      fun _ hy ↦ hp.closed i _ (in_scope (e i) x) (mem_filter.mp (he hy)).2
    refine ⟨(pull_count hscope).trans hs,?_⟩
    intro y hy
    obtain ⟨hu,ha⟩ := mem_filter.mp (he (mem_part.mp hy))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h ↦
      (mem_sdiff.mp hu).2 (mem_part.mp h)⟩,ha⟩

structure FirstReserve (G F : SimpleGraph V) (Y : Finset V) : Prop where
  positive : 0 < Y.card
  even : Even Y.card
  tough : Tough (G.induce (↑Y : Set V)) 2
  expansion : Expands G Y 4
  factor : ∀ x, 1000 * (offers F Y x).card ≤ f
  lists : ∃ A D : Finset V, Y = A ∪ D ∧ Disjoint A D ∧
    Modules.Children G A (univ \ Y) retainedQuota ∧
    Modules.Children G D (univ \ Y) (28 * Λ)

omit [Fintype B] [Fintype I] in
lemma RareChoice.localize (h : RareChoice G F e X N Y) (hp : Parts G e) (hf : F ≤ G) (i : B) :
    FirstReserve (G.comap (e i)) (F.comap (e i)) (part (e i) Y) := by
  obtain ⟨A,D,he,hd,hA,hD⟩ := h.lists
  refine ⟨(h.size i).1,(h.size i).2,(h.good i).1,(h.good i).2,?_,
    part (e i) A,part (e i) D,?_,?_,local_lists hp hA i,local_lists hp hD i⟩
  · intro x
    rw [Join.offers_card,hp.degree hf,← Join.offers_card]
    exact h.factor _
  · rw [he]
    ext x
    simp
  · exact disjoint_left.mpr fun _ hx hx' ↦
      disjoint_left.mp hd (mem_part.mp hx) (mem_part.mp hx')

lemma FirstReserve.core (h : FirstReserve G F Y) (hd : ∀ x, (F.neighborSet x).ncard = f) :
    1000 * Y.card ≤ Nat.card V ∧ (univ \ Y).Nonempty := by
  have hh := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ h.factor v)
  rw [← mul_sum,factor_sum hd,sum_const,card_univ,smul_eq_mul,← Nat.mul_assoc] at hh
  have hs := le_of_mul_le_mul_right hh (by decide : 0 < f)
  rw [Nat.card_eq_fintype_card]
  refine ⟨hs,card_pos.mp ?_⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have := h.positive
  omega

theorem rare_sets_of_draw (hp : Parts G e) (ht : ∀ i, Tough (G.comap (e i)) t₂)
    (hn : ∀ i, m₀ ≤ Nat.card (Z i)) (hf : F ≤ G)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (h : Additional X N)
    (draw : ∀ K : SimpleGraph V, (∀ S : Set V, G.IsIndepSet S →
      t₂ * S.ncard ≤ (neighbors G S).ncard) → (∀ x, (K.neighborSet x).ncard = t₂) →
      ∃ P : Finset V, Expands G P 1274 ∧
        (∀ x, 1365 ≤ (offers K P x).card ∧ (offers K P x).card ≤ 4875) ∧
        (∀ x, 2000 * (offers F P x).card ≤ f) ∧ ∀ i, 2000 * (X i ∩ P).card ≤ N i) :
    ∃ Y : Finset V, (∀ i, FirstReserve (G.comap (e i)) (F.comap (e i)) (part (e i) Y)) ∧
      ∀ i, 1000 * (X i ∩ Y).card ≤ N i := by
  obtain ⟨hne,hex,K,hK,hdeg⟩ := rare_inputs hp ht hn
  obtain ⟨P,he,hinc,hF,hX⟩ := draw K hex hdeg
  obtain ⟨Y,hy⟩ := rare_choice h e hp hne ht hK hd hdeg he hinc hF hX
  exact ⟨Y,hy.localize hp hf,hy.rows⟩

end Chvatal.V49.Quant

end

/- Chvatal.V49.Rare.Load -/
section

/-!
# The independent-set lists in the second rare choice

The load from lists of order j is at most 10⁻⁶⁰ · 2⁻ʲ.
This leaves room for separate upper and lower tests on each
neighborhood of the larger factor.
-/

namespace Chvatal.V49.Quant.Rare

open Real Finset LocalLemma Join.Sample
open scoped Classical

noncomputable section

def p : ℝ := 1 / (6 * Λ)
def g : ℕ := 71136 * 10^42

lemma pos : 0 < p := by norm_num [p,Λ]
lemma small : p ≤ 1 := by norm_num [p,Λ]
lemma mean_g : p * g = 3120 := by norm_num [p,Λ,g]
lemma mean_u : p * t₂ = 3250 := by norm_num [p,Λ,t₂]

lemma decimal (k : ℕ) : (10:ℝ)^k ≤ exp (2.4 * k) := by
  have hh := pow_le_pow_left₀ (by norm_num) Sampling.exp_lower 12
  rw [← exp_nat_mul] at hh
  have h : (10:ℝ)^5 ≤ exp (12 * 1) := by norm_num at hh ⊢; linarith only [hh]
  rw [← log_le_iff_le_exp (by norm_num),log_pow] at h
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  norm_num at h
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

lemma tiny : exp (-260) ≤ 1 / (10:ℝ)^100 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) ((decimal 100).trans (exp_le_exp.mpr (by norm_num)))

lemma summand (j : ℕ) (hj : 0 < j) :
    (10000:ℝ)*g*(10^20*(g:ℝ)^2)^(2*j-1) * exp (-610*j) ≤
      (1/10^60) * (1/2:ℝ)^j := by
  have h₁ : 10000*(g:ℝ) ≤ exp (2.4 * (51:ℕ)) :=
    le_trans (by norm_num [g]) (decimal 51)
  have h₂ : (10:ℝ)^20*(g:ℝ)^2 ≤ exp (2.4 * (114:ℕ)) :=
    le_trans (by norm_num [g]) (decimal 114)
  have h₃ : exp (-1) ≤ 1/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [Sampling.exp_lower]
  have h₄ : exp (-(2.4 * (60:ℕ))) ≤ 1/(10:ℝ)^60 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (decimal 60)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁
    (pow_le_pow_left₀ (by positivity) h₂ (2*j-1)) (by positivity) (by positivity))
    (exp_pos _).le).trans (le_trans ?_ (mul_le_mul h₄
      (pow_le_pow_left₀ (exp_pos _).le h₃ j) (by positivity) (by positivity)))
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  rw [Nat.cast_sub (by omega : 1 ≤ 2*j)]
  push_cast
  linarith only [show (1:ℝ) ≤ j by exact_mod_cast hj]

lemma geometric (T : Finset ℕ) (m : ℕ) (hm : ∀ j ∈ T, m ≤ j) :
    ∑ j ∈ T, (1/2 : ℝ)^j ≤ 2 * (1/2:ℝ)^m := by
  induction T using Finset.induction_on_min generalizing m with
  | empty => rw [sum_empty]; positivity
  | insert j T hj ih =>
    rw [sum_insert (show j ∉ T from fun h ↦ (lt_irrefl j) (hj j h))]
    have h := ih (j+1) hj
    rw [pow_succ] at h
    linarith only [h,pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (hm j (mem_insert_self _ _))]

variable {V I : Type*} [DecidableEq V] [Fintype I]

lemma list_load (A : I → Finset V) (n : I → ℕ) (hn : ∀ i, 0 < n i)
    (hc : ∀ x j, 0 < j →
      ((tests A n x j).card : ℝ) ≤ 10000*g*(10^20*(g:ℝ)^2)^(2*j-1)) (x : V) :
    load A (fun i ↦ exp (-610*n i)) x ≤ p/5000 := by
  let T := testsAt A x
  let U := T.image n
  have hh (i : I) (hi : i ∈ T) : n i ∈ U := mem_image_of_mem n hi
  have hj : ∀ j ∈ U, 1 ≤ j := by
    intro j h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hn i
  unfold load
  rw [← sum_fiberwise_of_maps_to' hh (fun j ↦ exp (-610*j))]
  refine le_trans (b := ∑ j ∈ U, (1/10^60) * (1/2:ℝ)^j) (sum_le_sum ?_) ?_
  · intro j h
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hc x j (hj j h)) (exp_pos _).le).trans
      (summand j (hj j h))
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (geometric U 1 hj) (by positivity)).trans
      (by norm_num [p,Λ])

end

end Chvatal.V49.Quant.Rare

end

/- Chvatal.V49.Rare.Tails -/
section

/-!
# Error probabilities for the second rare choice

For a neighborhood of the larger factor we test both tails separately.
The upper tail with tilt 0.4 has exponent at most −0.1 times the mean.
-/

namespace Chvatal.V49.Quant.Rare

open Real Finset Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def below (S : Finset V) := {u : V → Bool | ((selected S u).card : ℝ) < 0.42*p*S.card}
def above (S : Finset V) := {u : V → Bool | 1.5*p*S.card < ((selected S u).card : ℝ)}

omit [Fintype V] [DecidableEq V] in
lemma below_dep (S : Finset V) : Depends (below S) S := by
  intro u v he
  simp only [below,Set.mem_ofPred_eq,selected_eq S he]

omit [Fintype V] [DecidableEq V] in
lemma above_dep (S : Finset V) : Depends (above S) S := by
  intro u v he
  simp only [above,Set.mem_ofPred_eq,selected_eq S he]

lemma lower (S : Finset V) :
    (coins V pos small).law.prob (below S) ≤ exp (-0.21*p*S.card) := by
  have he : exp (-1) ≤ 0.37 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [Sampling.exp_lower]
  refine ((coins V pos small).tilted_bound (toss S)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (-1) (-0.42*p*S.card) _ ?_).trans (exp_le_exp.mpr ?_)
  · intro u hu
    change ((selected S u).card : ℝ) < 0.42*p*S.card at hu
    rw [Join.Sample.total]
    linarith only [hu]
  · rw [Join.Sample.mean]
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg pos.le (Nat.cast_nonneg S.card))]

lemma upper (S : Finset V) :
    (coins V pos small).law.prob (above S) ≤ exp (-0.1*p*S.card) := by
  have he : exp 0.4 ≤ 1.5 := by
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ((coins V pos small).tilted_bound (toss S)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    0.4 (0.6*p*S.card) _ ?_).trans (exp_le_exp.mpr ?_)
  · intro u hu
    change 1.5*p*S.card < ((selected S u).card : ℝ) at hu
    rw [Join.Sample.total]
    linarith only [hu]
  · rw [Join.Sample.mean]
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg pos.le (Nat.cast_nonneg S.card))]

lemma half {a : ℝ} (ha : a ≤ -260) : exp a ≤ 1/2 :=
  (exp_le_exp.mpr ha).trans (tiny.trans (by norm_num))

lemma independent_bound (S : Finset V) (j : ℕ) (hs : S.card = g*j) :
    (coins V pos small).law.prob (below S) ≤
      exp (-610*j) * exp (-2*(S.card*(p/1000))) := by
  rw [← exp_add]
  refine (lower S).trans (exp_le_exp.mpr ?_)
  rw [hs,Nat.cast_mul]
  linarith only [congrArg (fun z : ℝ ↦ z*j) mean_g, Nat.cast_nonneg (α := ℝ) j]

lemma degree_bound (S : Finset V) (hs : S.card = t₂) :
    (coins V pos small).law.prob (below S) ≤ exp (-260) * exp (-2*(S.card*(p/1000))) ∧
    (coins V pos small).law.prob (above S) ≤ exp (-260) * exp (-2*(S.card*(p/1000))) := by
  rw [← exp_add]
  exact ⟨(lower S).trans (exp_le_exp.mpr (by rw [hs]; linarith only [mean_u])),
    (upper S).trans (exp_le_exp.mpr (by rw [hs]; linarith only [mean_u]))⟩

lemma additional_bound (S : Finset V) (n : ℕ) (hs : S.card ≤ n) :
    (coins V pos small).law.prob (added S n) ≤
      exp (-(n:ℝ)/24000) * exp (-2*(S.card*(p/1000))) := by
  rw [← exp_add]
  refine (rare_upper pos small (by norm_num [p,Λ]) hs).trans (exp_le_exp.mpr ?_)
  have hc : (S.card:ℝ) ≤ n := by exact_mod_cast hs
  unfold p Λ
  norm_num
  linarith only [hc,Nat.cast_nonneg (α := ℝ) n]

end

end Chvatal.V49.Quant.Rare

end

/- Chvatal.V49.Rare.Rows -/
section

/-! # The three contributions to the incidence bound -/

namespace Chvatal.V49.Quant.Rare

open Real Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {G K : SimpleGraph V}

theorem expand_tests
    (hex : ∀ I : Set V, G.IsIndepSet I → t₂ * I.ncard ≤ (neighbors G I).ncard) :
    ∃ (H : Finset (Set V)) (A : ↥H → Finset V) (n : ↥H → ℕ),
      (∀ i, 0 < n i) ∧ (∀ i, (A i).card = g*n i) ∧
      (∀ x, load A (fun i ↦ exp (-610*n i)) x ≤ p/5000) ∧
      ∀ P : Finset V, (∀ i, 0.42*p*(A i).card ≤ ((A i ∩ P).card : ℝ)) →
        Expands G P 1274 := by
  have he : Rows.ExpandsBy G g := by
    intro I hi
    have hh : (t₂:ℝ) * I.ncard ≤ (neighbors G I).ncard := by exact_mod_cast hex I hi
    exact (mul_le_mul_of_nonneg_right (by norm_num [g,t₂] : 1.04*(g:ℝ) ≤ t₂)
      (Nat.cast_nonneg I.ncard)).trans hh
  obtain ⟨H,L,hs,hf,hc⟩ := Rows.independent_lists (by decide : 0 < g) he
  let A (D : ↥H) := (L D.val).toFinset
  let n (D : ↥H) := D.val.ncard
  have hn (D : ↥H) : 0 < n D := (hs D.val D.property).1
  have hd (D : ↥H) : (A D).card = (L D.val).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [A]
  refine ⟨H,A,n,hn,fun D ↦ (hd D).trans (hs _ D.property).2.1,?_,?_⟩
  · apply list_load A n hn
    intro x j hj
    have hle : (tests A n x j).card ≤
        (H.filter (fun E ↦ x ∈ L E ∧ (L E).ncard = g*j)).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro E hE
        obtain ⟨he₁,he₂⟩ := mem_filter.mp hE
        exact mem_filter.mpr ⟨E.property,Set.mem_toFinset.mp (mem_filter.mp he₁).2,
          (hs _ E.property).2.1.trans (congrArg (g*·) he₂)⟩
      · exact Subtype.val_injective.injOn
    exact_mod_cast hle.trans (hf _ _ hj)
  · intro P hP
    have hp := pos
    refine Join.expands_of_lists (by positivity : 0 ≤ 0.42*p) (by norm_num [p,Λ,g]) hc ?_
    intro D hD
    let E : ↥H := ⟨D,hD⟩
    have hh := hP E
    rw [hd,← Set.ncard_coe_finset,coe_inter] at hh
    have ha : (↑(A E) : Set V) = L D := Set.coe_toFinset _
    rw [ha] at hh
    exact hh

omit [Fintype V] in
lemma extra_load (X : I → Finset V) (N : I → ℕ)
    (hl : ∀ i, f₀ ≤ N i) (hi : ∀ x, (testsAt X x).card ≤ 5*f) (x : V) :
    load X (fun i ↦ exp (-(N i:ℝ)/24000)) x ≤ p/5000 := by
  refine le_trans (b := ∑ _i ∈ testsAt X x, (1/(10:ℝ)^100)) (sum_le_sum ?_) ?_
  · intro i _
    have hh : (1000000000:ℝ) ≤ N i := by exact_mod_cast hl i
    exact (exp_le_exp.mpr (by linarith only [hh] : -(N i:ℝ)/24000 ≤ -260)).trans tiny
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi x)) (by positivity)).trans
      (by norm_num [p,Λ,f])

lemma factor_load (hk : ∀ x, (K.neighborSet x).ncard = t₂) (x : V) :
    load (offers K univ) (fun _ ↦ exp (-260)) x ≤ p/5000 := by
  rw [Sampling.uniform_load]
  exact (mul_le_mul (Nat.cast_le.mpr (factor_at hk x)) tiny (exp_pos _).le
    (by positivity)).trans (by norm_num [p,Λ,t₂])

end

end Chvatal.V49.Quant.Rare

end

/- Chvatal.V49.Rare.Draw -/
section

/-!
# Sampling the second sparse set

The independent-set tests, the two tails for each high-degree
neighborhood, and all remaining tests each cost at most p/5000
per vertex. This allows all four families in one application of
the local lemma.
-/

namespace Chvatal.V49.Quant

open Real Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {G F K : SimpleGraph V}
    {X : I → Finset V} {N : I → ℕ}

namespace Rare

lemma offers_inter (K : SimpleGraph V) (x : V) (P : Finset V) :
    offers K P x = offers K univ x ∩ P := by
  ext v
  simp [offers,and_comm]

theorem draw (hex : ∀ I : Set V, G.IsIndepSet I → t₂ * I.ncard ≤ (neighbors G I).ncard)
    (hK : ∀ x, (K.neighborSet x).ncard = t₂)
    (X : I → Finset V) (N : I → ℕ) (hs : ∀ i, (X i).card ≤ N i)
    (hl : ∀ i, f₀ ≤ N i) (hi : ∀ x, (testsAt X x).card ≤ 5*f) :
    ∃ P : Finset V, Expands G P 1274 ∧
      (∀ x, 1365 ≤ (offers K P x).card ∧ (offers K P x).card ≤ 4875) ∧
      ∀ i, 2000 * (X i ∩ P).card ≤ N i := by
  obtain ⟨H,A,n,hn,hsz,hload,hexp⟩ := expand_tests hex
  let B := offers K univ
  have hb (v : V) : (B v).card = t₂ := by
    unfold B
    rw [Join.offers_card,coe_univ,Set.inter_univ,hK]
  let scope := Sum.elim A (Sum.elim B (Sum.elim B X))
  let bad := Sum.elim (fun i ↦ below (A i)) (Sum.elim (fun x ↦ below (B x))
    (Sum.elim (fun x ↦ above (B x)) (fun i ↦ added (X i) (N i))))
  let w := Sum.elim (fun i ↦ exp (-610*n i)) (Sum.elim (fun _ : V ↦ exp (-260))
    (Sum.elim (fun _ : V ↦ exp (-260)) (fun i ↦ exp (-(N i:ℝ)/24000))))
  have hd : ∀ i, Depends (bad i) (scope i) := by
    rintro (i|x|x|i)
    · exact below_dep _
    · exact below_dep _
    · exact above_dep _
    · exact added_depends _ _
  have hw : ∀ i, 0 ≤ w i := by
    rintro (i|x|x|i) <;> exact (exp_pos _).le
  have hw' : ∀ i, w i ≤ 1/2 := by
    rintro (i|x|x|i)
    · have h : (1:ℝ) ≤ n i := by exact_mod_cast hn i
      exact half (by linarith only [h] : -610*(n i:ℝ) ≤ -260)
    · exact half le_rfl
    · exact half le_rfl
    · have h : (1000000000:ℝ) ≤ N i := by exact_mod_cast hl i
      exact half (by linarith only [h] : -(N i:ℝ)/24000 ≤ -260)
  have hc : ∀ x, load scope w x ≤ p/1000 := by
    intro x
    unfold scope w B
    rw [Sampling.load_sum,Sampling.load_sum,Sampling.load_sum]
    linarith only [hload x,factor_load hK x,extra_load X N hl hi x,pos]
  have hprob : 0 < (coins V pos small).law.prob (avoid bad univ) := by
    apply (coins V pos small).of_uniform_incidence hd hw hw' hc
    rintro (i|x|x|i)
    · exact independent_bound _ _ (hsz i)
    · exact (degree_bound _ (hb x)).1
    · exact (degree_bound _ (hb x)).2
    · exact additional_bound _ _ (hs i)
  obtain ⟨u,hu⟩ := (coins V pos small).law.nonempty_of_pos hprob
  have h (i) : u ∉ bad i := hu i (mem_univ _)
  refine ⟨selected univ u,hexp _ ?_,?_,?_⟩
  · intro i
    rw [selected_inter]
    exact le_of_not_gt (h (.inl i))
  · intro x
    rw [offers_inter,selected_inter]
    have h₁ : 0.42*p*(B x).card ≤ ((selected (B x) u).card:ℝ) :=
      le_of_not_gt (h (.inr (.inl x)))
    have h₂ : ((selected (B x) u).card:ℝ) ≤ 1.5*p*(B x).card :=
      le_of_not_gt (h (.inr (.inr (.inl x))))
    rw [hb] at h₁ h₂
    have hh : (1365:ℝ) ≤ (selected (B x) u).card ∧
        ((selected (B x) u).card:ℝ) ≤ 4875 := by
      constructor <;> linarith only [mean_u,h₁,h₂]
    exact_mod_cast hh
  · intro i
    rw [selected_inter]
    have hh : ((selected (X i) u).card : ℝ) ≤ (N i:ℝ)/2000 :=
      le_of_not_gt (h (.inr (.inr (.inr i))))
    have he : 2000*((selected (X i) u).card : ℝ) ≤ N i := by linarith only [hh]
    exact_mod_cast he

lemma with_factor {d a : ℕ} (X : I → Finset V) (N : I → ℕ)
    (hs : ∀ i, (X i).card ≤ N i) (hl : ∀ i, a ≤ N i)
    (hi : ∀ x, (testsAt X x).card ≤ 4*d)
    (hF : ∀ x, (F.neighborSet x).ncard = d) (ha : a ≤ d) :
    let Y := Sum.elim X (offers F univ)
    let m := Sum.elim N (fun _ : V ↦ d)
    (∀ i, (Y i).card ≤ m i) ∧ (∀ i, a ≤ m i) ∧
      ∀ x, (testsAt Y x).card ≤ 5*d := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|x)
    · exact hs i
    · change (offers F univ x).card ≤ d
      rw [Join.offers_card,coe_univ,Set.inter_univ,hF]
  · rintro (i|x)
    · exact hl i
    · exact ha
  · intro x
    exact (sum_load X (offers F univ) hi (factor_at hF) x).trans_eq (by ring)

end Rare

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Rare.Sample -/
section

/-! # Include ordinary factor neighborhoods among the additional lists -/

namespace Chvatal.V49.Quant

open Real Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {G F K : SimpleGraph V}
    {X : I → Finset V} {N : I → ℕ}

lemma Rare.combine {d a : ℕ} (X : I → Finset V) (N : I → ℕ)
    (hs : ∀ i, (X i).card ≤ N i) (hl : ∀ i, a ≤ N i)
    (hi : ∀ x, (testsAt X x).card ≤ 4*d)
    (hF : ∀ x, (F.neighborSet x).ncard = d) (ha : a ≤ d)
    (run : ∀ (Y : I ⊕ V → Finset V) (m : I ⊕ V → ℕ), (∀ i, (Y i).card ≤ m i) →
      (∀ i, a ≤ m i) → (∀ x, (testsAt Y x).card ≤ 5*d) →
      ∃ P : Finset V, Expands G P 1274 ∧
        (∀ x, 1365 ≤ (offers K P x).card ∧ (offers K P x).card ≤ 4875) ∧
        ∀ i, 2000 * (Y i ∩ P).card ≤ m i) :
    ∃ P : Finset V, Expands G P 1274 ∧
      (∀ x, 1365 ≤ (offers K P x).card ∧ (offers K P x).card ≤ 4875) ∧
      (∀ x, 2000 * (offers F P x).card ≤ d) ∧ ∀ i, 2000 * (X i ∩ P).card ≤ N i := by
  let Y := Sum.elim X (offers F univ)
  let m := Sum.elim N (fun _ : V ↦ d)
  obtain ⟨hs',hl',hi'⟩ := Rare.with_factor X N hs hl hi hF ha
  obtain ⟨P,he,hk,hr⟩ := run Y m hs' hl' hi'
  refine ⟨P,he,hk,?_,fun i ↦ hr (.inl i)⟩
  intro x
  rw [Rare.offers_inter]
  exact hr (.inr x)

lemma Rare.length_le : f₀ ≤ f := by decide

theorem rare_sample (h : Additional X N)
    (hex : ∀ I : Set V, G.IsIndepSet I → t₂ * I.ncard ≤ (neighbors G I).ncard)
    (hF : ∀ x, (F.neighborSet x).ncard = f)
    (hK : ∀ x, (K.neighborSet x).ncard = t₂) :
    ∃ P : Finset V, Expands G P 1274 ∧
      (∀ x, 1365 ≤ (offers K P x).card ∧ (offers K P x).card ≤ 4875) ∧
      (∀ x, 2000 * (offers F P x).card ≤ f) ∧ ∀ i, 2000 * (X i ∩ P).card ≤ N i := by
  exact Rare.combine X N h.size h.long h.incidence hF Rare.length_le (Rare.draw hex hK)

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Screen -/
section

/-!
# Matching tests for the two selections within higher modules

The first enlargement has adequate toughness and retains at
least p/3 of each factor neighborhood. A subcubic spanning
tree on that enlargement therefore extends to a tree of
maximum degree at most 3 + 12a. Every other vertex is a leaf.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe w

variable {V : Type w} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {p ν δ c : ℝ} {a u r d τ ρ g ℓ z : ℕ}

lemma Scale.screen (h : Scale p a u r d τ ρ g) (ht : Rate p ν a g ℓ)
    (hc : 0 ≤ c) (hf : 0 < z)
    {Y : Finset V} (hne : Y.Nonempty) (htough : Tough (G.induce (↑Y : Set V)) τ)
    (hs : F ≤ G) (hdeg : ∀ x, (F.neighborSet x).ncard = z)
    (hin : ∀ x, p/3 * z ≤ ((F.neighborSet x ∩ (↑Y : Set V)).ncard : ℝ))
    (hd : δ = 3/4 ∨ δ = 1/2) (hpow : Power G δ c) :
    ∃ H : Finset (Finset (V × V)), Bundle (a^4) (ν/4) H ∧
      ∀ A : Finset V, Y ⊆ A → (∀ M ∈ H, p^2/2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power (G.induce (↑A : Set V)) (δ-1/4) ((a:ℝ)^8*(c+1)) := by
  have ha : 1 ≤ p / 3 * ((12 * a : ℕ) : ℝ) := by
    have hh : (0:ℝ) < a := Nat.cast_pos.mpr ((by decide : 0 < 10^7).trans_le h.range.1)
    have hl := (div_le_iff₀ (by positivity)).mp h.prob.1
    push_cast
    linarith only [hl]
  have hmin : ∀ v ∉ (↑Y : Set V), z ≤ (F.neighborSet v ∩ (↑Y : Set V)).ncard * (12*a) := by
    intro v _
    have hh : (z : ℝ) ≤ ((F.neighborSet v ∩ (↑Y : Set V)).ncard : ℝ) * ((12*a : ℕ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right (hin v) (Nat.cast_nonneg (12*a)),
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg z)]
    exact_mod_cast hh
  obtain ⟨T,hT,htree,_,_,hlow,hleaf⟩ :=
    htough.extend_by_leaves h.tough.1 hne hf hs (fun v ↦ (hdeg v).le) hmin
  have hout : ∀ v ∉ Y, (T.neighborSet v).ncard = 1 := by
    intro v hv
    obtain ⟨x,_,he⟩ := hleaf v hv
    rw [he,Set.ncard_singleton]
  have hb : ∀ v, (T.neighborSet v).ncard ≤ 3+12*a := by
    intro v
    by_cases hv : v ∈ Y
    · exact hlow v hv
    · rw [hout v hv]
      omega
  obtain ⟨H,hh,hh'⟩ := Sampling.transfer h.range.1 h.range.2 ht.lower
    h.prob.1 (h.prob.2.trans (by norm_num)) hc hd hpow hT htree hb
  exact ⟨H,hh,fun A hA ↦ hh' A (fun v hv ↦ hout v (fun hy ↦ hv (hA hy)))⟩

variable {B : Type*} [Fintype B] {Z : B → Type w} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V} {P Y : Finset V}

lemma Scale.screen_parts (h : Scale p a u r d τ ρ g) (ht : Rate p ν a g ℓ) (hc : 0 ≤ c)
    (hp : Parts G e) (hne : ∀ i, Nonempty (Z i))
    (hf : F ≤ G) (hz : 0 < z) (hdeg : ∀ x, (F.neighborSet x).ncard = z)
    (hin : ∀ x, p/3 * z ≤ ((offers F P x).card : ℝ))
    (hPY : P ⊆ Y) (hy : Good G e Y τ ρ)
    (hd : δ = 3/4 ∨ δ = 1/2) (hpow : ∀ i, Power (G.comap (e i)) δ c) :
    ∃ H : Finset (Finset (V × V)), Bundle (a^4) (ν/4) H ∧
      ∀ A : Finset V, Y ⊆ A → (∀ M ∈ H, p^2/2 * M.card ≤ ((retain M A).card : ℝ)) →
        Powers G e A (fun _ ↦ δ) ((a:ℝ)^8*(c+1)) := by
  have localH (i : B) : ∃ H : Finset (Finset (Z i × Z i)), Bundle (a^4) (ν/4) H ∧
      ∀ A : Finset (Z i), part (e i) Y ⊆ A →
        (∀ M ∈ H, p^2/2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power ((G.comap (e i)).induce (↑A : Set (Z i))) (δ-1/4) ((a:ℝ)^8*(c+1)) := by
    let F' := F.comap (e i)
    have hs : F' ≤ G.comap (e i) := fun _ _ he ↦ hf he
    have he : ∀ v, (F'.neighborSet v).ncard = z :=
      fun v ↦ (hp.degree_all hf i v).trans (hdeg _)
    have hi : ∀ v, p / 3 * z ≤
        ((F'.neighborSet v ∩ (↑(part (e i) Y) : Set (Z i))).ncard : ℝ) := by
      intro v
      unfold F'
      rw [hp.degree hf,← Join.offers_card]
      exact (hin (e i v)).trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hPY)))
    obtain ⟨v⟩ := hne i
    have hpos := h.pos
    have hb := lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.mpr hz)) (hi v)
    obtain ⟨x,_,hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hb).ne'
    exact h.screen ht hc hz ⟨x,hx⟩ (hy i).1 hs he hi hd (hpow i)
  choose H hh himp using localH
  refine ⟨bundles e H,hp.combine hh,?_⟩
  intro A hA hkeep i
  apply himp i _ (part_mono _ hA)
  intro M hm
  have he := hkeep (liftMatch (e i) M) (mem_bundles.mpr ⟨i,M,hm,rfl⟩)
  rw [lift_card,lift_keep,lift_card] at he
  exact he

omit [Fintype V] in
lemma matching_incidence {H : Finset (Finset (V × V))} (hb : Bundle (a^4) (ν/4) H)
    (x : V) (r : ℕ) :
    ((tests (fun j : ↥H ↦ support j.val) (fun j ↦ j.val.card) x r).card : ℝ) ≤
      Real.exp (ν*r/4) := by
  rw [show ν * (r:ℝ) / 4 = ν/4 * r by ring]
  refine le_trans (Nat.cast_le.mpr ?_) (hb.freq x r)
  apply card_le_card_of_injOn Subtype.val
  · intro M hm
    obtain ⟨he₁,he₂⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨M.property,(mem_filter.mp he₁).2,he₂⟩
  · exact Subtype.val_injective.injOn

omit [Fintype V] in
lemma retain_union (Y U : Finset V) (M : Finset (V × V)) :
    (retain M U).card ≤ (retain M (Y ∪ U)).card := by
  apply card_le_card
  intro e he
  obtain ⟨he,he₁,he₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,mem_union_right _ he₁,mem_union_right _ he₂⟩

end

end Chvatal.V49.Quant

/-!
# Partitions for the rare choice

A factor neighborhood uses parts of size at most 1.96 k.
For the additional rows we use parts of size at most 4000,
allowing for the final partial part in the numerical estimate.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

def plusMax := 196 * (k / 100)

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {G F : SimpleGraph V}
    {X : I → Finset V} {N : I → ℕ} {S Y P U : Finset V} {L : Set (Set V)} {j : ℕ}

lemma factor_ordinary (hd : ∀ x, (F.neighborSet x).ncard = f) :
    Ordinary rareMin (offers F univ) (fun _ ↦ f) := by
  have hh (x : V) : (offers F univ x).card = f := by
    rw [Join.offers_card,coe_univ,Set.inter_univ,hd]
  rw [← show (fun x ↦ (offers F univ x).card) = (fun _ ↦ f) from funext hh]
  exact ordinary_of_total (fun i ↦ (by decide : rareMin ≤ f).trans_eq (hh i).symm)
    (by decide) (factor_at hd)

lemma Additional.partitions (h : Additional X N) (hd : ∀ x, (F.neighborSet x).ncard = f) :
    ∃ L : Set (Set V), (∀ x, {y | Join.Together L x y}.ncard ≤ dPlus) ∧
      (∀ v, Controls L (offers F univ v) (partsNeeded f plusMax)) ∧
      ∀ i, Controls L (X i) (partsNeeded (X i).card 4000) := by
  obtain ⟨L,hl,hc⟩ := indexed_cuts (by decide : 0 < plusMax) (factor_at hd)
  obtain ⟨M,hm,hc'⟩ := indexed_cuts (by decide : 0 < 4000) h.incidence
  refine ⟨L ∪ M,?_,?_,fun i ↦ (hc' i).mono Set.subset_union_right⟩
  · intro x
    have hs : {y | Join.Together (L ∪ M) x y} ⊆
        {y | Join.Together L x y} ∪ {y | Join.Together M x y} := by
      rintro y ⟨W,hw,hxy⟩
      exact hw.elim (fun h ↦ .inl ⟨W,h,hxy⟩) (fun h ↦ .inr ⟨W,h,hxy⟩)
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add (hl x) (hm x)).trans (by decide)))
  · intro x
    have hh := hc x
    rw [Join.offers_card,coe_univ,Set.inter_univ,hd] at hh
    exact hh.mono Set.subset_union_left

omit [Fintype V] in
lemma Controls.final {a : ℝ} (h : Controls L S j)
    (hl : ∀ W ∈ L, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2)
    (hp : ((S ∩ P).card : ℝ) ≤ a) (hu : ((S ∩ U).card : ℝ) ≤ a) :
    ((S ∩ (Y ∪ U)).card : ℝ) ≤ 2*a + 2*j := by
  have hc : ((S ∩ Y).card : ℝ) ≤ (S ∩ P).card + 2*j := by exact_mod_cast h P Y hl
  have hb : ((S ∩ (Y ∪ U)).card : ℝ) ≤ (S ∩ Y).card + (S ∩ U).card := by
    rw [inter_union_distrib_left]
    exact_mod_cast card_union_le (S ∩ Y) (S ∩ U)
  linarith only [hc,hb,hp,hu]

omit [Fintype V] in
lemma Additional.final (h : Additional X N)
    (hc : ∀ i, Controls L (X i) (partsNeeded (X i).card 4000))
    (hl : ∀ W ∈ L, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2)
    (hp : ∀ i, ((X i ∩ P).card : ℝ) ≤ (N i : ℝ)/2000)
    (hu : ∀ i, ((X i ∩ U).card : ℝ) ≤ (N i : ℝ)/2000) (i : I) :
    400*(X i ∩ (Y ∪ U)).card ≤ N i := by
  have hh := (hc i).final hl (hp i) (hu i)
  have he : 1000*(X i ∩ (Y ∪ U)).card ≤ N i + 2000 * partsNeeded (X i).card 4000 := by
    have hb : 1000*((X i ∩ (Y ∪ U)).card : ℝ) ≤ N i + 2000 * partsNeeded (X i).card 4000 := by
      linarith only [hh]
    exact_mod_cast hb
  have h₀ := h.long i
  have h₁ := h.size i
  unfold partsNeeded at he
  unfold f₀ at h₀
  omega

lemma degree_bound (hc : ∀ v, Controls L (offers F univ v) (partsNeeded f plusMax))
    (hl : ∀ W ∈ L, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2)
    (hp : ∀ v, ((offers F univ v ∩ P).card : ℝ) ≤ 1.05*pPlus*f)
    (hu : ∀ v, ((offers F univ v ∩ U).card : ℝ) ≤ 1.05*pPlus*f) (v : V) :
    ((offers F (Y ∪ U) v).card : ℝ) ≤ 1.549*f/k := by
  have he : offers F univ v ∩ (Y ∪ U) = offers F (Y ∪ U) v := by
    ext; simp [offers,and_comm]
  rw [← he]
  exact ((hc v).final hl (hp v) (hu v)).trans (by norm_num [partsNeeded,plusMax,pPlus,k,f])

lemma factor_low (hd : ∀ x, (F.neighborSet x).ncard = f)
    (h : Accurate pPlus (offers F univ) (fun _ ↦ f) P) (x : V) :
    0.95 * pPlus * f ≤ ((offers F P x).card : ℝ) := by
  have he : (offers F univ x).card = f := by
    rw [Join.offers_card,coe_univ,Set.inter_univ,hd]
  have hi : offers F univ x ∩ P = offers F P x := by ext; simp [offers,and_comm]
  rw [← hi]
  exact (h x).2 he

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Selection -/
section

/-!
# The first host selection at toughness 10⁵²

We combine the first random draw, the partitions of the
ordinary lists, and the paths making the selected set tough.
All supersets have the same toughness guarantee, so the two
prescribed vertices may be added after this choice.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V}
    {A : Levels V} {P Y : Finset V} {L : Set (Set V)}
    {p : ℝ} {a u r d τ ρ g c : ℕ}

omit [Fintype V] in
lemma extend_expansion (hel : Expands G P (needed τ ρ)) (h : P ⊆ Y) :
    Expands G Y ρ := by
  intro I hi
  refine ((Nat.mul_le_mul_right I.card (le_max_left ρ _)).trans (hel _ hi)).trans
    (card_le_card ?_)
  exact biUnion_subset.mpr fun x hx y hy ↦
    mem_biUnion.mpr ⟨x,hx,filter_subset_filter _ h hy⟩

lemma Scale.pay (h : Scale p a u r d τ ρ g) [Nonempty V]
    (ht : Tough G u) (hex : Expands G P (needed τ ρ))
    (hf : F ≤ G) (hc : 0 < c) (hd : ∀ x, (F.neighborSet x).ncard = c)
    (hin : ∀ x, p/3 * c ≤ ((offers F P x).card : ℝ))
    (hl : ∀ x, {y | Join.Together L x y}.ncard ≤ d) :
    ∃ Y : Finset V, P ⊆ Y ∧
      (∀ W ∈ L, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∀ U : Finset V, Y ⊆ U → Tough (G.induce (↑U : Set V)) τ := by
  have hp := h.pos
  have hs := h.rounds.2
  have he : (partitions τ + 1)*(100*partitions τ + 100*partitions τ) ≤ needed τ ρ := by
    refine le_trans ?_ (le_max_right _ _)
    exact le_of_eq (by ring)
  have hz : (0:ℝ) < u := Nat.cast_pos.mpr h.tough.2
  obtain ⟨Y,hy,hg,hu⟩ := Quant.enlarge (m := 100*partitions τ) (a := 100*partitions τ)
    (fun _ : Unit ↦ (univ : Finset V))
    h.rounds.1 hs (by positivity) le_rfl he hex (fun _ ↦ univ_nonempty)
    (by simp) (by simp) hf hc (fun x ↦ (hd x).le)
    (show 0 < p/3 by positivity) (fun x ↦ by rw [← Join.offers_card]; exact hin x)
    hz (fun _ ↦ Join.tough_on_univ ht le_rfl) hl (by
      push_cast
      exact h.cost)
  refine ⟨Y,hy,hg,?_⟩
  intro U hU
  have hh := hu U hU ()
  have he : U ∩ univ = U := inter_eq_left.mpr (subset_univ _)
  rw [he] at hh
  exact hh

lemma FirstSet.choose [Nonempty V] (ha : Stages G A K)
    (ht : Tough G t₀) (hn : t₀+1 ≤ Nat.card V)
    (hf : F ≤ G) (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    ∃ Y, FirstDraw G A K F Y := by
  obtain ⟨P,hP,hE⟩ := first_scale.sample_long first_rate
    (fun I hi ↦ V49.Factor.expand ht hn hi) _ _ (ha.ordinary hd)
  have hh (U) (hu : U ∈ allRows A K F) :
      ((U ∩ P).card : ℝ) ≤ 1.05*pFirst*U.card ∧
      0.95*pFirst*U.card ≤ ((U ∩ P).card : ℝ) :=
    ⟨(hP ⟨U,hu⟩).1,(hP ⟨U,hu⟩).2 rfl⟩
  have hin (x : V) : pFirst/3 * f₀ ≤ ((offers F P x).card : ℝ) := by
    have hu := (hh (offers F univ x) (Or.inl (host_row hd x))).2
    have he : offers F univ x ∩ P = offers F P x := by ext; simp [offers,and_comm]
    rw [he,Join.offers_card F univ,coe_univ,Set.inter_univ,hd] at hu
    norm_num [pFirst,f₀] at hu ⊢
    linarith only [hu]
  obtain ⟨L,hl,hc⟩ := ha.partitions hd
  obtain ⟨Y,hs,hY,hu⟩ := first_scale.pay ht hE hf (by decide) hd hin hl
  refine ⟨Y,hu,extend_expansion hE hs,?_⟩
  intro U hU
  have h₁ := hh _ hU
  have h₂ : (U ∩ P).card ≤ (U ∩ Y).card := card_le_card (inter_subset_inter_left hs)
  have h₃ : ((U ∩ Y).card : ℝ) ≤ (U ∩ P).card + 2 * firstParts U := by
    exact_mod_cast hc U hU P Y hY
  exact ⟨h₁.2.trans (Nat.cast_le.mpr h₂),h₃.trans (add_le_add_left h₁.1 _)⟩

theorem first_set (ht : Tough G t₀) (hn : t₀+1 ≤ Nat.card V) (x y : V) :
    ∃ (A : Levels V) (K F : SimpleGraph V) (P : Finset V),
      Stages G A K ∧ F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = f₀) ∧
      x ∈ P ∧ y ∈ P ∧ FirstSet G A K F P := by
  let : Nonempty V := ⟨x⟩
  obtain ⟨A,K,ha⟩ := levels G
  obtain ⟨F,hf,hd⟩ := initial_factor ht ((by decide : f₀ + 1 ≤ t₀ + 1).trans hn)
  obtain ⟨Y,hY⟩ := FirstSet.choose ha ht hn hf hd
  exact ⟨A,K,F,insert x (insert y Y),ha,hf,hd,by simp,by simp,adjoin ha hd hY x y⟩

end

end Chvatal.V49.Quant

/-!
# The second host selection

We apply the high-probability draw inside the host reserve,
using its inherited expansion. The two marked vertices are
removed only after the paths have ensured toughness.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] {G K F : SimpleGraph V} {H J : SimpleGraph W} {A : Levels V}
    {P : Finset V} {e : W ↪ V} {S : I → Finset W}

lemma FirstSet.inside_draw (h : FirstSet G A K F P) (he : scope e = P)
    (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (hex : ∀ U : Set W, J.IsIndepSet U → ρ₀ * U.ncard ≤ (neighbors J U).ncard)
    (hf : ∀ x, (H.neighborSet x).ncard = f₀)
    (hs : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (hn : ∀ i, (S i).card = 340) :
    ∃ B : Finset W, Accurate pInner (outerRows e P F H)
        (fun i ↦ (outerRows e P F H i).card) B ∧
      Expands J B (needed τ' 1) ∧ (∀ i, ((S i ∩ B).card : ℝ) ≤ 2*pInner*340) := by
  obtain ⟨B,hB,hE,hW,_⟩ := outer_scale.sample outer_rate hex _ _
    (h.outer_ordinary he hd hf) S (fun _ : Empty ↦ ∅) (fun i ↦ (hn i).le)
    (by simp) (reserve_load hs) (by simp [testsAt]) (by intro; exact ⟨rfl,rfl,rfl⟩)
  exact ⟨B,hB,hE,hW⟩

lemma FirstSet.inside [Nonempty W] (h : FirstSet G A K F P) (he : scope e = P)
    (hd : ∀ x, (F.neighborSet x).ncard = f₀)
    (hex : ∀ U : Set W, J.IsIndepSet U → ρ₀ * U.ncard ≤ (neighbors J U).ncard)
    (ht : Tough J τ₀) (hj : H ≤ J) (hf : ∀ x, (H.neighborSet x).ncard = f₀)
    (hs : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (hn : ∀ i, (S i).card = 340)
    (M : Finset W) (hm : M.card ≤ 2) :
    ∃ Y : Finset W, Tough (J.induce (↑(Y \ M) : Set W)) 49999 ∧
      (∀ i, SideCounts (outerRows e P F H i) Y M) ∧
      ∀ i, 146 ≤ (S i \ (Y ∪ M)).card := by
  obtain ⟨B,hB,hE,hW⟩ := h.inside_draw he hd hex hf hs hn
  have hin (x : W) : pInner/3 * f₀ ≤ ((offers H B x).card : ℝ) := by
    have hu := (hB (.inl x)).2 rfl
    change 0.95 * pInner * (offers H univ x).card ≤ ((offers H univ x ∩ B).card : ℝ) at hu
    have he : offers H univ x ∩ B = offers H B x := by ext; simp [offers,and_comm]
    rw [he,Join.offers_card H univ,coe_univ,Set.inter_univ,hf] at hu
    unfold pInner at hu ⊢
    linarith only [hu,Nat.cast_nonneg (α := ℝ) f₀]
  obtain ⟨L,hl,hc,hc'⟩ := outer_partitions hd hf e P hs hn
  obtain ⟨Y,hy,hg,hu⟩ := outer_scale.pay ht hE hj (by decide) hf hin hl
  refine ⟨Y,outer_tough hm (hu _ (Subset.refl _)),?_,?_⟩
  · intro i
    refine outer_sides hm (h.long he hf i) ?_ ?_
    · exact ((hB i).2 rfl).trans (Nat.cast_le.mpr
        (card_le_card (inter_subset_inter_left hy)))
    · have hh : ((outerRows e P F H i ∩ Y).card : ℝ) ≤
          (outerRows e P F H i ∩ B).card + 2 * partsNeeded (outerRows e P F H i).card 11 := by
        exact_mod_cast hc i B Y hg
      exact hh.trans (add_le_add_left (hB i).1 _)
  · intro i
    refine left_over hm (hn i) ?_
    have hh : ((S i ∩ Y).card : ℝ) ≤ (S i ∩ B).card + 2 * 31 := by
      exact_mod_cast hc' i B Y hg
    exact hh.trans (add_le_add_left (hW i) _)

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Plus -/
section

/-!
# Choosing the larger reserve above level one

The module graphs are the disjoint parts of G. Lists from the host may
meet many parts, so we apply each random draw on their union. The
component estimates and degree bounds are returned on each part.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe w

variable {V : Type w} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {B I : Type*} [Fintype B] [Fintype I] {Z : B → Type w}
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V}
    {X : I → Finset V} {N : I → ℕ} {Y : Finset V}

structure Plus (G F : SimpleGraph V) (Y : Finset V) : Prop where
  tough : Tough (G.induce (↑Y : Set V)) τPlus
  expansion : Expands G Y ρPlus
  power : Power (G.induce (↑Y : Set V)) (1/2) (2*(k:ℝ)^8)
  low : ∀ v, 0.95*pPlus*f ≤ ((offers F Y v).card : ℝ)
  high : ∀ v, ((offers F Y v).card : ℝ) ≤ 1.549*f/k

lemma Plus.size (h : Plus G F Y) (hd : ∀ x, (F.neighborSet x).ncard = f) :
    Nat.card V ≤ 8*k*Y.card ∧ 200*Y.card ≤ Nat.card V := by
  have hh (v : V) : f ≤ 8*k*(offers F Y v).card ∧ 200*(offers F Y v).card ≤ f := by
    have hl := h.low v
    have hu := h.high v
    norm_num [pPlus,k,f] at hl hu
    have ha : (f:ℝ) ≤ 8*k*((offers F Y v).card:ℝ) := by
      norm_num [k,f]; linarith only [hl]
    have hb : 200*((offers F Y v).card : ℝ) ≤ f := by
      norm_num [f]; linarith only [hu]
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  have ha := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (hh v).1)
  have hc := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (hh v).2)
  rw [← mul_sum,factor_sum hd,sum_const,card_univ,smul_eq_mul,← Nat.mul_assoc] at ha hc
  rw [Nat.card_eq_fintype_card]
  exact ⟨le_of_mul_le_mul_right ha (by decide : 0 < f),
    le_of_mul_le_mul_right hc (by decide : 0 < f)⟩

theorem plus_sets (hp : Parts G e) (ht : ∀ i, Tough (G.comap (e i)) t₂)
    (hn : ∀ i, m₀ ≤ Nat.card (Z i)) (hpow : ∀ i, Power (G.comap (e i)) (3/4) 1)
    (hf : F ≤ G) (hd : ∀ x, (F.neighborSet x).ncard = f) (h : Additional X N) :
    ∃ R : Finset V, (∀ i, Plus (G.comap (e i)) (F.comap (e i)) (part (e i) R)) ∧
      ∀ i, 400*(X i ∩ R).card ≤ N i := by
  have hne (i : B) : Nonempty (Z i) :=
    (Nat.card_pos_iff.mp ((by decide : 0 < m₀).trans_le (hn i))).1
  have he := across hp (fun i _ hi ↦ V49.Factor.expand (ht i) (hn i) hi)
  obtain ⟨P,hP,hE,hX⟩ := rare_first he _ _ (factor_ordinary hd) h
  have hl := factor_low hd hP
  have hin (x : V) : pPlus/3 * f ≤ ((offers F P x).card : ℝ) :=
    le_trans (by norm_num [pPlus,f,k]) (hl x)
  obtain ⟨L,hl',hc,hc'⟩ := h.partitions hd
  obtain ⟨Y,hs,hY,hu⟩ := add_paths_parts e plus_scale.rounds.2 plus_scale.rounds.1
    plus_scale.pos plus_scale.budget (le_max_right _ _) (le_max_left ρPlus _) hE hp hne ht
    hf (by decide : 0 < f) hd (fun v ↦ by rw [← Join.offers_card]; exact hin v) hl'
  obtain ⟨H,hh,hkeep⟩ := plus_scale.screen_parts plus_rate (by norm_num : (0:ℝ) ≤ 1)
    hp hne hf (by decide : 0 < f) hd hin hs (hu _ (Subset.refl _)) (.inl rfl) hpow
  obtain ⟨U,hU,hM,hX'⟩ := rare_second _ _ (factor_ordinary hd) (fun j : ↥H ↦ j.val)
    (fun j ↦ hh.good _ j.property)
    (fun j ↦ (by decide : rareMin ≤ k^4).trans (hh.long _ j.property))
    (matching_incidence hh) h
  have hpow' := hkeep (Y ∪ U) subset_union_left (fun M hm ↦ (hM ⟨M,hm⟩).trans
    (Nat.cast_le.mpr (retain_union Y U M)))
  have hb := degree_bound hc hY (fun x ↦ (hP x).1) hU
  refine ⟨Y ∪ U,?_,h.final hc' hY hX hX'⟩
  intro i
  obtain ⟨ht',he'⟩ := hu (Y ∪ U) subset_union_left i
  refine ⟨ht',he',?_,?_,?_⟩
  · have hh' := hpow' i
    rw [show (3:ℝ)/4-1/4 = 1/2 by norm_num,
      show (k:ℝ)^8*(1+1) = 2*(k:ℝ)^8 by ring] at hh'
    exact hh'
  · intro v
    rw [Join.offers_card,hp.degree hf,← Join.offers_card]
    exact (hl _).trans (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (hs.trans subset_union_left))))
  · intro v
    rw [Join.offers_card,hp.degree hf,← Join.offers_card]
    exact hb _

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Inner -/
section

/-!
# Choosing the smaller reserve above level one

We work in the graph on the larger reserve. The first draw gives
the lower bounds on the long rows, and its enlargement establishes
toughness. A second draw meets the matching tests. The two upper
bounds on the disjoint short rows leave at least seventeen choices
in each row even after paying for the enlargement.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    {G : SimpleGraph V} {W : I → Finset V} {S : J → Finset V}

theorem inner_draw [Nonempty V] (ht : Tough G τPlus) (ho : 1081 ≤ Nat.card V)
    (hex : ∀ I : Set V, G.IsIndepSet I → ρPlus * I.ncard ≤ (neighbors G I).ncard)
    (hpow : Power G (1/2) (2*(k:ℝ)^8))
    (hS : Ordinary (10^7) S (fun j ↦ (S j).card))
    (hw : Pairwise (fun i j ↦ Disjoint (W i) (W j))) (hn : ∀ i, (W i).card = 340) :
    ∃ R : Finset V, Tough (G.induce (↑R : Set V)) 2 ∧ Expands G R q ∧
      Power (G.induce (↑R : Set V)) (1/4) ((k:ℝ)^17) ∧
      (∀ j, 0.95*pInner*(S j).card ≤ ((S j ∩ R).card : ℝ)) ∧
      ∀ i, 17 ≤ (W i \ R).card := by
  obtain ⟨F,hf,hd⟩ := plus_factor ht ho
  obtain ⟨P,hP,hE,hW,hF⟩ := inner_scale.sample inner_rate hex _ _ hS W (offers F univ)
    (fun i ↦ (hn i).le) (factor_card hd) (reserve_load hw) (factor_at hd)
    (by intro; exact ⟨rfl,rfl,rfl⟩)
  have hin (v : V) : pInner/3 * (1080:ℕ) ≤ ((offers F P v).card : ℝ) := by
    have hh := hF v
    have he : offers F univ v ∩ P = offers F P v := by ext; simp [offers,and_comm]
    rw [he] at hh
    push_cast
    linarith only [hh]
  obtain ⟨L,hl,hc⟩ := reserve_cuts hw hn
  obtain ⟨Y,hs,hY,hu⟩ := inner_scale.pay ht hE hf (by decide : 0 < 1080) hd hin hl
  have hi (v : V) : pInner/3 * (1080:ℕ) ≤
      ((F.neighborSet v ∩ (↑Y : Set V)).ncard : ℝ) := by
    rw [← Join.offers_card]
    exact (hin v).trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs)))
  have hy : Y.Nonempty := by
    have hh := hi (Classical.arbitrary V)
    have hpos := inner_scale.pos
    obtain ⟨x,_,hx⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hh)).ne'
    exact ⟨x,hx⟩
  obtain ⟨H,hh,hkeep⟩ := inner_scale.screen inner_rate
    (by positivity : 0 ≤ 2*(k:ℝ)^8) (by decide : 0 < 1080) hy (hu _ (Subset.refl _))
    hf hd hi (.inr rfl) hpow
  obtain ⟨U,_,hm,hW'⟩ := Sampling.second inner_scale.pos
    (inner_scale.prob.2.trans (by norm_num)) inner_rate.cutoff inner_rate.upper
    (by norm_num [pInner]) _ _ hS (fun j : ↥H ↦ j.val)
    (fun j ↦ hh.good _ j.property)
    (fun j ↦ (by decide : 10^7 ≤ (10^7)^4).trans (hh.long _ j.property))
    (matching_incidence hh) W (fun i ↦ (hn i).le) (reserve_load hw)
    (by intro; exact ⟨rfl,rfl,rfl⟩)
  refine ⟨Y ∪ U,hu _ subset_union_left,extend_expansion hE (hs.trans subset_union_left),?_,?_,?_⟩
  · have hh' := hkeep (Y ∪ U) subset_union_left (fun M hM ↦ (hm ⟨M,hM⟩).trans
      (Nat.cast_le.mpr (retain_union Y U M)))
    rw [show (1:ℝ)/2-1/4 = 1/4 by norm_num] at hh'
    exact hh'.enlarge (by norm_num [k])
  · intro j
    exact ((hP j).2 rfl).trans (Nat.cast_le.mpr
      (card_le_card (inter_subset_inter_left (hs.trans subset_union_left))))
  · intro i
    apply remaining_inner (hn i)
    exact ((hc i).final hY (hW i) (hW' i)).trans (by push_cast; linarith)

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Higher -/
section

/-!
# Cores, marks and children in a higher module

On a single module, the first reserve supplies the expansion needed
to pack cores and find disjoint lists of length 340. We sample the
second reserve with these lists and the old factor neighborhoods.
The choice of five children is made after both draws.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {X B : Finset V} {J : V → Finset V}

omit [Fintype V] in
lemma incl_scope (X : Finset V) : scope (inclusion X) = X := by
  ext x
  rw [mem_scope]
  exact ⟨fun ⟨y,he⟩ ↦ he ▸ y.property,fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩

lemma Plus.ordinary (h : Plus G F X) (hd : ∀ v, (F.neighborSet v).ncard = f) :
    Ordinary (10^7) (fun v ↦ part (inclusion X) (offers F X v))
      (fun v ↦ (part (inclusion X) (offers F X v)).card) := by
  have hh (v : V) : f₀ ≤ (part (inclusion X) (offers F X v)).card := by
    rw [pull_count (by rw [incl_scope]; exact filter_subset _ _)]
    have hh := h.low v
    exact_mod_cast le_trans (by norm_num [pPlus,k,f,f₀] : (f₀:ℝ) ≤ 0.95*pPlus*f) hh
  have hb (x : V) : (testsAt (offers F X) x).card ≤ f := by
    refine (card_le_card ?_).trans (factor_at hd x)
    exact fun _ hx ↦ mem_filter.mpr ⟨mem_univ _,filter_subset_filter _
      (subset_univ X) (mem_filter.mp hx).2⟩
  have ho := ordinary_of_total hh (by decide : f ≤ f₀^4) (pull_load (inclusion X) _ hb)
  exact ⟨ho.size,fun v ↦ (by decide : 10^7 ≤ f₀).trans (hh v),ho.incidence⟩

lemma Plus.marks (h : Plus G F X) (R : Finset ↥(↑X : Set V))
    (hl : ∀ v, 0.95*pInner*(part (inclusion X) (offers F X v)).card ≤
      ((part (inclusion X) (offers F X v) ∩ R).card : ℝ)) (v : V) :
    βR*f ≤ ((offers F (R.image (inclusion X)) v).card : ℝ) ∧
      ((offers F (R.image (inclusion X)) v).card : ℝ) ≤ 1.549*f/k := by
  have hs : R.image (inclusion X) ⊆ X := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  have he : offers F X v ∩ R.image (inclusion X) = offers F (R.image (inclusion X)) v := by
    ext x
    exact ⟨fun hx ↦ mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩,
      fun hx ↦ mem_inter.mpr ⟨filter_subset_filter _ hs hx,(mem_filter.mp hx).1⟩⟩
  have ht : offers F X v ⊆ scope (inclusion X) := by rw [incl_scope]; exact filter_subset _ _
  have hh := hl v
  rw [pull_count ht,pull_inter ht,he] at hh
  refine ⟨?_,(Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h.high v)⟩
  exact le_trans (by norm_num [βR,pInner,pPlus,f,k] :
    βR*f ≤ 0.95*pInner*(0.95*pPlus*f))
    ((mul_le_mul_of_nonneg_left (h.low v) (by norm_num [pInner])).trans hh)

omit [Fintype V] in
lemma reserve_children (hj : (↑B : Set V).PairwiseDisjoint J)
    (hs : ∀ v ∈ B, (J v).card = l₀ ∧ J v ⊆ offers G X v)
    (R : Finset ↥(↑X : Set V))
    (hh : ∀ v : ↥B, 17 ≤ (part (inclusion X) (J v.val) \ R).card) :
    Modules.Children G B (X \ R.image (inclusion X)) 5 := by
  have enough (v) (hv : v ∈ B) : 5 ≤ (J v \ R.image (inclusion X)).card := by
    refine (by decide : 5 ≤ 17).trans ((hh ⟨v,hv⟩).trans ?_)
    apply card_le_card_of_injOn (inclusion X)
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_part.mp hx,?_⟩
      intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact hx' ((inclusion X).injective he ▸ hy)
    · exact (inclusion X).injective.injOn
  choose! A ha he using fun v hv ↦ exists_subset_card_eq (enough v hv)
  refine ⟨A, fun _ hx _ hy hn ↦ (hj hx hy hn).mono
    ((ha _ hx).trans sdiff_subset) ((ha _ hy).trans sdiff_subset),?_⟩
  intro v hv
  refine ⟨he v hv,?_⟩
  intro w hw
  obtain ⟨hw,hr⟩ := mem_sdiff.mp (ha v hv hw)
  obtain ⟨hu,he⟩ := mem_filter.mp ((hs v hv).2 hw)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,hr⟩,he⟩

structure Higher (G F : SimpleGraph V) (X : Finset V) where
  plus : Plus G F X
  cores : Set (Set V)
  packed : Packed (Core G n₀ t₁) (↑X : Set V)ᶜ cores
  nonempty : cores.Nonempty
  coreFactor : ∀ i : ↥cores, SimpleGraph (Vertices cores i)
  coreSub : ∀ i, coreFactor i ≤ G.induce i.val
  coreRegular : ∀ i v, ((coreFactor i).neighborSet v).ncard = f
  left : Finset V
  remainder : (↑left : Set V) = (↑X : Set V)ᶜ \ ⋃₀ cores
  marks : Finset ↥(↑X : Set V)
  children : Modules.Children G left (X \ marks.image (inclusion X)) 5
  tough : Tough ((G.induce (↑X : Set V)).induce (↑marks : Set ↥(↑X : Set V))) 2
  expand : Expands (G.induce (↑X : Set V)) marks q
  power : Power ((G.induce (↑X : Set V)).induce (↑marks : Set ↥(↑X : Set V))) (1/4) ((k:ℝ)^17)
  degree : ∀ v, βR*f ≤ ((offers F (marks.image (inclusion X)) v).card : ℝ) ∧
    ((offers F (marks.image (inclusion X)) v).card : ℝ) ≤ 1.549*f/k

theorem Plus.higher (h : Plus G F X) (ht : Tough G t₂) (ho : m₀ ≤ Nat.card V)
    (hd : ∀ v, (F.neighborSet v).ncard = f) : Nonempty (Higher G F X) := by
  obtain ⟨hl,hu⟩ := h.size hd
  have hn : 1081 ≤ Nat.card ↥(↑X : Set V) := by
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
    have hh := ho.trans hl
    unfold m₀ t₂ k at hh
    omega
  let : Nonempty ↥(↑X : Set V) := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨D,B,hD,hne,hB,⟨J,hj,hs⟩,hF⟩ := Quant.cores ht ho (by omega : 2*X.card ≤ Nat.card V)
    h.expansion
  choose K hK hk using hF
  let W (v : ↥B) := part (inclusion X) (J v.val)
  have hw : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
    intro i j hne
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp
      (hj i.property j.property (fun e ↦ hne (Subtype.ext e))) (mem_part.mp hx) (mem_part.mp hy)
  have hw' (v : ↥B) : (W v).card = 340 := by
    unfold W
    rw [pull_count (by rw [incl_scope]; exact (hs v.val v.property).2.trans (filter_subset _ _))]
    exact (hs v.val v.property).1
  obtain ⟨R,hr,he,hp,hm,hc⟩ := inner_draw h.tough hn (inherited h.expansion) h.power
    (h.ordinary hd) hw hw'
  exact ⟨⟨h,D,hD,hne,K,hK,hk,B,hB,R,reserve_children hj hs R hc,hr,he,hp,h.marks R hm⟩⟩

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Family -/
section

/-!
# Simultaneous reserves in the higher modules of a packed family

The choice of the subfamily precedes the sample. In particular, we can
use all modules lying above level one. Lists from the host are charged
against their original lengths, including entries outside the subfamily.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe w

variable {V W : Type w} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G F K : SimpleGraph V} {A : Levels V} {D E : Set (Set V)} {P : Finset V}
    {B : Set (Finset V)}

lemma additional_old (hb : Bank B f₀ f (4*f)) (e : W ↪ V) :
    Additional (old B e) (sizes B) :=
  ⟨fun i ↦ restrict_size e i.val,fun i ↦ (hb.size _ i.property).1,old_incidence hb e⟩

omit [Fintype V] in
lemma old_count (e : W ↪ V) (Y : Finset W) (U : Finset V) :
    (restrictTo e U ∩ Y).card = (U ∩ Y.image e).card := by
  have he : (restrictTo e U ∩ Y).image e = U ∩ Y.image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2,mem_image_of_mem _ hy'⟩
    · intro hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hy⟩,rfl⟩
  rw [← he,card_image_of_injective _ e.injective]

structure HigherFamily (G : SimpleGraph V) (E : Set (Set V)) (B : Set (Finset V)) where
  separate : E.PairwiseDisjoint id
  factor : ∀ i : ↥E, SimpleGraph (Vertices E i)
  sub : ∀ i, factor i ≤ G.induce i.val
  degree : ∀ i x, ((factor i).neighborSet x).ncard = f
  reserve : Finset (Sigma (Vertices E))
  small : ∀ U ∈ B, 400 * (U ∩ reserve.image (place separate)).card ≤ U.card
  inside : ∀ i, Higher (G.induce i.val) (factor i) (part (inc (Vertices E) i) reserve)

/-- Construct the larger reserve simultaneously, then the smaller
reserve and the nonempty family of cores independently in each part. -/
theorem Family.higher (h : Family G A P D) (hs : E ⊆ D) (hb : Bank B f₀ f (4*f)) :
    Nonempty (HigherFamily G E B) := by
  have hd : E.PairwiseDisjoint id := fun _ hi _ hj ↦ h.disjoint (hs hi) (hs hj)
  let J (i : ↥E) := G.induce i.val
  have ht (i : ↥E) : Tough (J i) t₂ := (h.good _ (hs i.property)).2.2.1.2
  have ho (i : ↥E) : m₀ ≤ Nat.card (Vertices E i) := by
    rw [Nat.card_coe_set_eq]
    exact (h.good _ (hs i.property)).2.2.1.1
  have hp (i : ↥E) : Power (J i) (3/4) 1 := (h.good _ (hs i.property)).2.2.2.1
  choose L hL hdeg using fun i ↦ (module_factors (ht i) (ho i)).1
  obtain ⟨Y,hy,hsmall⟩ := plus_sets (graph_parts J)
    (fun i ↦ by rw [comap_graphs]; exact ht i) ho
    (fun i ↦ by rw [comap_graphs]; exact hp i) (graphs_mono hL) (degree_graphs hdeg)
    (additional_old hb (place hd))
  refine ⟨⟨hd,L,hL,hdeg,Y,?_,?_⟩⟩
  · intro U hu
    rw [← old_count]
    exact hsmall ⟨U,hu⟩
  · intro i
    have hh := hy i
    rw [comap_graphs,comap_graphs] at hh
    exact Classical.choice (hh.higher (ht i) (ho i) (hdeg i))

def upperModules (A : Levels V) (D : Set (Set V)) :=
  {U ∈ D | ∀ v ∈ U, 2 ≤ A.level v}

theorem Family.above (h : Family G A P D) (ha : Stages G A K)
    (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    Nonempty (HigherFamily G (upperModules A D) (allRows A K F)) :=
  h.higher (fun _ hu ↦ hu.1) (ha.bank hd)

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.RareUnion -/
section

/-!
# Simultaneous reserves in the first level

The original lengths of rows from the host are used throughout.
The whole complement of the reserve in each module is a nonempty core.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F K : SimpleGraph V}
    {A : Levels V} {D E : Set (Set V)} {P : Finset V} {B : Set (Finset V)}

theorem rare_sets {J I : Type*} [Fintype J] [Fintype I] {Z : J → Type u}
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V}
    {X : I → Finset V} {N : I → ℕ}
    (hp : Parts G e) (ht : ∀ i, Tough (G.comap (e i)) t₂)
    (hn : ∀ i, m₀ ≤ Nat.card (Z i)) (hf : F ≤ G)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (h : Additional X N) :
    ∃ Y : Finset V, (∀ i, FirstReserve (G.comap (e i)) (F.comap (e i)) (part (e i) Y)) ∧
      ∀ i, 1000 * (X i ∩ Y).card ≤ N i :=
  rare_sets_of_draw hp ht hn hf hd h (fun _ hex hk ↦ rare_sample h hex hd hk)

structure FirstFamily (G : SimpleGraph V) (E : Set (Set V)) (B : Set (Finset V)) where
  separate : E.PairwiseDisjoint id
  factor : ∀ i : ↥E, SimpleGraph (Vertices E i)
  sub : ∀ i, factor i ≤ G.induce i.val
  degree : ∀ i x, ((factor i).neighborSet x).ncard = f
  reserve : Finset (Sigma (Vertices E))
  small : ∀ U ∈ B, 1000 * (U ∩ reserve.image (place separate)).card ≤ U.card
  inside : ∀ i, FirstReserve (G.induce i.val) (factor i) (part (inc (Vertices E) i) reserve)

theorem Family.first_reserves (h : Family G A P D) (hs : E ⊆ D) (hb : Bank B f₀ f (4*f)) :
    Nonempty (FirstFamily G E B) := by
  have hd : E.PairwiseDisjoint id := fun _ hi _ hj ↦ h.disjoint (hs hi) (hs hj)
  let J (i : ↥E) := G.induce i.val
  have ht (i : ↥E) : Tough (J i) t₂ := (h.good _ (hs i.property)).2.2.1.2
  have ho (i : ↥E) : m₀ ≤ Nat.card (Vertices E i) := by
    rw [Nat.card_coe_set_eq]
    exact (h.good _ (hs i.property)).2.2.1.1
  choose L hL hdeg using fun i ↦ (module_factors (ht i) (ho i)).1
  obtain ⟨Y,hy,hsmall⟩ := rare_sets (graph_parts J)
    (fun i ↦ by rw [comap_graphs]; exact ht i) ho
    (graphs_mono hL) (degree_graphs hdeg) (additional_old hb (place hd))
  refine ⟨⟨hd,L,hL,hdeg,Y,?_,?_⟩⟩
  · intro U hu
    rw [← old_count]
    exact hsmall ⟨U,hu⟩
  · intro i
    have hh := hy i
    rw [comap_graphs,comap_graphs] at hh
    exact hh

def lowerModules (A : Levels V) (D : Set (Set V)) :=
  {U ∈ D | ∀ v ∈ U, A.level v = 1}

theorem Family.below (h : Family G A P D) (ha : Stages G A K)
    (hd : ∀ x, (F.neighborSet x).ncard = f₀) :
    Nonempty (FirstFamily G (lowerModules A D) (allRows A K F)) :=
  h.first_reserves (fun _ hu ↦ hu.1) (ha.bank hd)

omit [DecidableEq V] in
lemma Family.split_levels (h : Family G A P D) :
    D = lowerModules A D ∪ upperModules A D ∧ Disjoint (lowerModules A D) (upperModules A D) := by
  constructor
  · ext U
    refine ⟨fun hu ↦ ?_,fun hu ↦ hu.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
    obtain ⟨i,hi,_,hs⟩ := (h.good _ hu).2.2.2.2
    by_cases he : i = 1
    · exact .inl ⟨hu,fun x hx ↦ (hs _ hx).trans he⟩
    · exact .inr ⟨hu,fun x hx ↦ by rw [hs _ hx]; omega⟩
  · refine Set.disjoint_left.mpr ?_
    intro U hlo hhi
    obtain ⟨x,hx⟩ := (h.good _ hlo.1).2.1
    have := hhi.2 x hx
    rw [hlo.2 x hx] at this
    omega

def both (L : FirstFamily G (lowerModules A D) B) (H : HigherFamily G (upperModules A D) B) :=
  L.reserve.image (place L.separate) ∪ H.reserve.image (place H.separate)

lemma both_small (L : FirstFamily G (lowerModules A D) B) (H : HigherFamily G (upperModules A D) B)
    (U : Finset V) (hu : U ∈ B) : 200 * (U ∩ both L H).card ≤ U.card := by
  unfold both
  rw [inter_union_distrib_left]
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  have h₁ := L.small U hu
  have h₂ := H.small U hu
  omega

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Host -/
section

/-!
# The two host reserves and the higher modules

The first choice is made on the whole graph. Its disjoint reserve
lists for uncovered vertices are pulled back to the induced graph
before the second choice. We keep 145 entries per list outside the
second choice and off the marked pair for the tree construction.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V}
    {A : Levels V} {P B : Finset V} {x y : V}

abbrev On (P : Finset V) := ↥(↑P : Set V)

def marked (P : Finset V) (x y : V) := part (inclusion P) {x,y}

structure Host (G F : SimpleGraph V) (P B : Finset V) (x y : V) where
  factor : SimpleGraph (On P)
  sub : factor ≤ G.induce (↑P : Set V)
  degree : ∀ v, (factor.neighborSet v).ncard = f₀
  picked : Finset (On P)
  tough : Tough ((G.induce (↑P : Set V)).induce
    (↑(picked \ marked P x y) : Set (On P))) 49999
  counts : ∀ i, SideCounts (outerRows (inclusion P) P F factor i) picked (marked P x y)
  lists : ↥B → Finset (On P)
  separate : Pairwise (fun i j ↦ Disjoint (lists i) (lists j))
  size : ∀ i, (lists i).card = 145
  free : ∀ i, lists i ⊆ univ \ (picked ∪ marked P x y)
  adjacent : ∀ i, ∀ v ∈ lists i, G.Adj i.val v.val

theorem FirstSet.host_reserve (h : FirstSet G A K F P) (ho : t₀+1 ≤ Nat.card V)
    (hd : ∀ v, (F.neighborSet v).ncard = f₀) (hc : Modules.Children G B P l₀)
    (x y : V) : Nonempty (Host G F P B x y) := by
  have hn : f₀+1 ≤ Nat.card (On P) := by
    rw [On,Nat.card_coe_set_eq,Set.ncard_coe_finset]
    have hh := ho.trans h.size.1
    unfold f₀ t₀ at *
    omega
  let : Nonempty (On P) := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨H,hf,hdeg⟩ := selected_factor h.tough hn
  obtain ⟨J,hj,hs⟩ := hc
  let W (v : ↥B) := part (inclusion P) (J v.val)
  have hw : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
    intro i j hne
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp
      (hj i.property j.property (fun e ↦ hne (Subtype.ext e))) (mem_part.mp hx) (mem_part.mp hy)
  have hw' (v : ↥B) : (W v).card = 340 := by
    unfold W
    rw [pull_count (by rw [incl_scope]; exact (hs v.val v.property).2.trans (filter_subset _ _))]
    exact (hs v.val v.property).1
  have hm : (marked P x y).card ≤ 2 :=
    (restrict_size (inclusion P) {x,y}).trans ((card_insert_le x {y}).trans (by simp))
  obtain ⟨Y,ht,hr,hl⟩ := h.inside (incl_scope P) hd (inherited h.expansion)
    h.tough hf hdeg hw hw' (marked P x y) hm
  choose L hL he using fun i ↦ exists_subset_card_eq ((by decide : 145 ≤ 146).trans (hl i))
  refine ⟨⟨H,hf,hdeg,Y,ht,hr,L,?_,he,?_,?_⟩⟩
  · intro i j hne
    exact (hw hne).mono ((hL i).trans sdiff_subset) ((hL j).trans sdiff_subset)
  · intro i
    exact (hL i).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
  · intro i v hv
    exact (mem_filter.mp ((hs _ i.property).2
      (mem_part.mp (mem_sdiff.mp (hL _ hv)).1))).2

namespace Host

variable (H : Host G F P B x y)

def link := H.picked \ marked P x y
def base := (univ : Finset (On P)) \ (H.picked ∪ marked P x y)

omit [Fintype V] in
lemma base_link : Disjoint H.base H.link := by
  exact disjoint_left.mpr fun _ ha hb ↦
    (mem_sdiff.mp ha).2 (mem_union_left _ (mem_sdiff.mp hb).1)

omit [Fintype V] in
lemma factor_bounds (v : On P) :
    (180*f₀ ≤ 1000*(offers H.factor H.link v).card ∧
      1000*(offers H.factor H.link v).card ≤ 382*f₀) ∧
    (618*f₀ ≤ 1000*(offers H.factor H.base v).card ∧
      1000*(offers H.factor H.base v).card ≤ 820*f₀) := by
  have hh : SideCounts (offers H.factor univ v) H.picked (marked P x y) := H.counts (.inl v)
  have he : offers H.factor univ v ∩ H.link = offers H.factor H.link v := by
    ext; simp [offers,and_comm]
  have he' : offers H.factor univ v \ (H.picked ∪ marked P x y) = offers H.factor H.base v := by
    ext; simp [offers,base,and_comm]
  unfold SideCounts at hh
  unfold link at he
  rw [factor_card H.degree,he,he'] at hh
  exact hh

lemma host_bound (h : FirstSet G A K F P) (v : V) :
    f₀ ≤ 180 * (offers F (H.base.image (inclusion P)) v).card := by
  let U := offers F P v
  have hh : 618 * (part (inclusion P) U).card ≤
      1000 * (part (inclusion P) U \ (H.picked ∪ marked P x y)).card :=
    (H.counts (.inr v)).2.1
  have hu : U ⊆ scope (inclusion P) := by rw [incl_scope]; exact filter_subset _ _
  rw [pull_count hu] at hh
  have he : (part (inclusion P) U \ (H.picked ∪ marked P x y)).card ≤
      (offers F (H.base.image (inclusion P)) v).card := by
    apply card_le_card_of_injOn (inclusion P)
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hz'⟩),
        (mem_filter.mp (mem_part.mp hz)).2⟩
    · exact (inclusion P).injective.injOn
  have hlo : 18*f₀ ≤ 1000*U.card := (h.host v).1
  omega

end Host

structure Reserves (G : SimpleGraph V) (x y : V) where
  levels : Levels V
  patches : SimpleGraph V
  stages : Stages G levels patches
  factor : SimpleGraph V
  sub : factor ≤ G
  degree : ∀ v, (factor.neighborSet v).ncard = f₀
  selected : Finset V
  left_mem : x ∈ selected
  right_mem : y ∈ selected
  first : FirstSet G levels patches factor selected
  modules : Set (Set V)
  packed : Family G levels selected modules
  nonempty : modules.Nonempty
  left : Finset V
  remainder : (↑left : Set V) = (↑selected : Set V)ᶜ \ ⋃₀ modules
  outside : Host G factor selected left x y
  higher : HigherFamily G (upperModules levels modules) (allRows levels patches factor)

theorem reserves (ht : Tough G t₀) (ho : t₀+1 ≤ Nat.card V) (x y : V) :
    Nonempty (Reserves G x y) := by
  let : Nonempty V := ⟨x⟩
  obtain ⟨A,K,F,P,ha,hf,hd,hx,hy,h⟩ := first_set ht ho x y
  obtain ⟨D,B,hD,hne,hB,hc,_⟩ := h.modules ha
  obtain ⟨H⟩ := h.host_reserve ho hd hc x y
  obtain ⟨L⟩ := hD.above ha hd
  exact ⟨⟨A,K,ha,F,hf,hd,P,hx,hy,h,D,hD,hne,B,hB,H,L⟩⟩

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.Available -/
section

/-!
# Available entries and the two factor assignments

The old rows see at most one two-hundredth of their entries
in the two module choices together. We derive the resulting
availability for the next sampling and the Hall assignments
conditional on the prescribed counts in that sampling.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V}
    {A : Levels V} {U P R C : Finset V}

def available (P R : Finset V) := univ \ (P ∪ R)

lemma available_count (U P R : Finset V) :
    U.card ≤ (U ∩ available P R).card + (U ∩ P).card + (U ∩ R).card := by
  have he : U ∩ available P R = U \ (P ∪ R) := by ext; simp [available]
  have hh := card_sdiff_add_card_inter U (P ∪ R)
  rw [inter_union_distrib_left] at hh
  rw [he]
  have := card_union_le (U ∩ P) (U ∩ R)
  omega

lemma FirstSet.long_available (h : FirstSet G A K F P)
    (hr : ∀ U ∈ allRows A K F, 200*(U ∩ R).card ≤ U.card) (hu : U ∈ longRows A K) :
    724*U.card ≤ 1000*(U ∩ available P R).card := by
  have := available_count U P R
  have := h.upper U hu
  have := hr U (.inr hu)
  omega

lemma FirstSet.host_available (h : FirstSet G A K F P)
    (hd : ∀ v, (F.neighborSet v).ncard = f₀)
    (hr : ∀ U ∈ allRows A K F, 200*(U ∩ R).card ≤ U.card) (v : V) :
    974*f₀ ≤ 1000*(offers F (available P R) v).card := by
  have he (S : Finset V) : offers F univ v ∩ S = offers F S v := by
    ext; simp [offers,and_comm]
  have ha := available_count (offers F univ v) P R
  have hb := hr _ (.inl (host_row hd v))
  rw [factor_card hd,he,he,he] at ha
  rw [factor_card hd,he] at hb
  have := (h.host v).2
  omega

lemma module_available (hd : ∀ v, (F.neighborSet v).ncard = f)
    (hr : ∀ v, 200*(offers F R v).card ≤ f) (v : V) :
    995*f ≤ 1000*(offers F (univ \ R) v).card := by
  have ha := card_sdiff_add_card_inter (offers F univ v) R
  have he : offers F univ v ∩ R = offers F R v := by ext; simp [offers,and_comm]
  have he' : offers F univ v \ R = offers F (univ \ R) v := by ext; simp [offers,and_comm]
  rw [he,he',factor_card hd] at ha
  have := hr v
  omega

lemma Plus.degree_limit (h : Plus G F R) (v : V) : 200*(offers F R v).card ≤ f := by
  have hu := h.high v
  have hc : 200*((offers F R v).card:ℝ) ≤ f := by
    norm_num [k,f] at hu ⊢
    linarith only [hu]
  exact_mod_cast hc

omit [Fintype V] in
lemma assign_factor {z : ℕ} {a d : ℝ} (hz : 0 < z) (hs : F ≤ G)
    (hd : 0 < d) (hm : (5:ℕ) * d ≤ a)
    (hin : ∀ v, a * z ≤ ((offers F C v).card : ℝ))
    (hout : ∀ v, ((offers F P v).card : ℝ) ≤ d * z) : Modules.Children G P C 5 := by
  apply children
  intro X hx
  refine (degree_hall (F := F) (P := C) hz hd hm
    (fun x _ ↦ hin x) (fun y _ ↦ hout y) hx).trans (card_le_card ?_)
  intro y hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hs he⟩⟩

lemma FirstSet.five (h : FirstSet G A K F P) (hs : F ≤ G)
    (hd : ∀ v, (F.neighborSet v).ncard = f₀)
    (hr : ∀ U ∈ allRows A K F, 200*(U ∩ R).card ≤ U.card)
    (hc : ∀ v, 0.995*0.108*(offers F (available P R) v).card ≤ ((offers F C v).card : ℝ)) :
    Modules.Children G P C 5 := by
  refine assign_factor (by decide : 0 < f₀) hs (by norm_num : (0:ℝ) < 0.0205)
    (a := 0.1026) (by norm_num) ?_ ?_
  · intro v
    have hh : 974*(f₀:ℝ) ≤ 1000*(offers F (available P R) v).card := by
      exact_mod_cast h.host_available hd hr v
    linarith only [hh,hc v,Nat.cast_nonneg (α := ℝ) f₀]
  · intro v
    have hh : 10000*((offers F P v).card:ℝ) ≤ 205*f₀ := by exact_mod_cast (h.host v).2
    linarith only [hh]

lemma module_five (hs : F ≤ G) (hd : ∀ v, (F.neighborSet v).ncard = f)
    (hr : ∀ v, 200*(offers F R v).card ≤ f)
    (hc : ∀ v, 0.98*0.026*(offers F (univ \ R) v).card ≤ ((offers F C v).card : ℝ)) :
    Modules.Children G R C 5 := by
  refine assign_factor (by decide : 0 < f) hs (by norm_num : (0:ℝ) < 1/200)
    (a := 0.025) (by norm_num) ?_ ?_
  · intro v
    have hh : 995*(f:ℝ) ≤ 1000*(offers F (univ \ R) v).card := by
      exact_mod_cast module_available hd hr v
    linarith only [hh,hc v,Nat.cast_nonneg (α := ℝ) f]
  · intro v
    have hh : 200*((offers F R v).card:ℝ) ≤ f := by exact_mod_cast hr v
    linarith only [hh]

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.RareHost -/
section

/-!
# Available vertices for the last sampling

The two reserve families are chosen on disjoint collections of modules.
The bounds on a row apply even when it meets both collections.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

structure AllReserves (G : SimpleGraph V) (x y : V) where
  host : Reserves G x y
  first : FirstFamily G (lowerModules host.levels host.modules)
    (allRows host.levels host.patches host.factor)

theorem all_reserves (ht : Tough G t₀) (ho : t₀+1 ≤ Nat.card V) (x y : V) :
    Nonempty (AllReserves G x y) := by
  obtain ⟨H⟩ := reserves ht ho x y
  exact ⟨⟨H,Classical.choice (H.packed.below H.stages H.degree)⟩⟩

namespace AllReserves

variable (R : AllReserves G x y)

def plus := both R.first R.host.higher

def available := Quant.available R.host.selected R.plus

lemma small (U : Finset V) (hu : U ∈ allRows R.host.levels R.host.patches R.host.factor) :
    200 * (U ∩ R.plus).card ≤ U.card := both_small R.first R.host.higher U hu

lemma long (U : Finset V) (hu : U ∈ longRows R.host.levels R.host.patches) :
    724 * U.card ≤ 1000 * (U ∩ R.available).card :=
  R.host.first.long_available R.small hu

lemma host_factor (v : V) : 974 * f₀ ≤ 1000 * (offers R.host.factor R.available v).card :=
  R.host.first.host_available R.host.degree R.small v

end AllReserves

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Modules.CoreTests -/
section

/-!
# Tests for the two expansion colours in a higher core

Choose the tests once, before the choice of colours. Either A or
the final cover colour may be passed to the same implication.
The last estimate supplies two distinct neighbours for every
vertex of the pivot colour, using the factor of the core.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

def coreScale : ℕ := 10^30

variable {V : Type*} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {B C : Finset V}

def CoreTests (G : SimpleGraph V) :=
  ∃ (H : Finset (Set V)) (U : ↥H → Finset V) (n : ↥H → ℕ),
    (∀ i, 0 < n i) ∧ (∀ i, (U i).card = coreScale*n i) ∧
    (∀ x j, 0 < j → (tests U n x j).card ≤
      10000*coreScale*(10^20*coreScale^2)^(2*j-1)) ∧
    ∀ P : Finset V, (∀ i, 0.98*0.041*(U i).card ≤ ((U i ∩ P).card : ℝ)) →
      Expands G P t

theorem core_tests (ht : Tough G t₁) (ho : n₀ ≤ Nat.card V) : CoreTests G := by
  have he : Rows.ExpandsBy G coreScale := by
    intro I hi
    have hh : (t₁:ℝ) * I.ncard ≤ (neighbors G I).ncard := by
      exact_mod_cast V49.Factor.expand ht ((by decide : t₁+1 ≤ n₀).trans ho) hi
    exact (mul_le_mul_of_nonneg_right
      (by norm_num [coreScale,t₁,f] : 1.04*(coreScale:ℝ) ≤ t₁)
      (Nat.cast_nonneg I.ncard)).trans hh
  obtain ⟨H,L,hs,hf,hc⟩ := Rows.independent_lists (by decide : 0 < coreScale) he
  let U (D : ↥H) := (L D.val).toFinset
  let n (D : ↥H) := D.val.ncard
  have hd (D : ↥H) : (U D).card = (L D.val).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [U]
  refine ⟨H,U,n,fun i ↦ (hs _ i.property).1,fun i ↦ (hd i).trans (hs _ i.property).2.1,?_,?_⟩
  · intro x j hj
    refine le_trans ?_ (hf x j hj)
    apply card_le_card_of_injOn Subtype.val
    · intro E hE
      obtain ⟨he₁,he₂⟩ := mem_filter.mp hE
      exact mem_filter.mpr ⟨E.property,Set.mem_toFinset.mp (mem_filter.mp he₁).2,
        (hs _ E.property).2.1.trans (congrArg (coreScale*·) he₂)⟩
    · exact Subtype.val_injective.injOn
  · intro P hP
    refine Join.expands_of_lists (by norm_num : (0:ℝ) ≤ 0.98*0.041)
      (by norm_num [t,coreScale]) hc ?_
    intro D hD
    let E : ↥H := ⟨D,hD⟩
    have hh := hP E
    rw [hd,← Set.ncard_coe_finset,coe_inter] at hh
    have ha : (↑(U E) : Set V) = L D := Set.coe_toFinset _
    rw [ha] at hh
    exact hh

lemma Higher.tests {X : Finset V} (h : Higher G F X) (i : ↥h.cores) :
    CoreTests (G.induce i.val) := by
  obtain ⟨hs,ht⟩ := (h.packed.good _ i.property).2.2
  exact core_tests ht (by rwa [Nat.card_coe_set_eq])

omit [Fintype V] in
lemma core_pivots (hc : ∀ v, 0.995*0.102*f ≤ ((offers F C v).card : ℝ))
    (hb : ∀ v, ((offers F B v).card : ℝ) ≤ 1.02*0.041*f) : Modules.Children F B C 2 := by
  apply children
  intro X hx
  exact degree_hall (by decide : 0 < f) (by norm_num : (0:ℝ) < 1.02*0.041)
    (a := 0.995*0.102) (by norm_num) (fun v _ ↦ hc v) (fun v _ ↦ hb v) hx

end

end Chvatal.V49.Quant

end
