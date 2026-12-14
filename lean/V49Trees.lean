import Chvatal.Cells.Branching
import Chvatal.Modules.Colors
import Chvatal.Modules.Reps
import Chvatal.Modules.Reserved
import Chvatal.Modules.Selections
import Chvatal.V49.Modules.Paths
import V49Part4

/- Chvatal.V49.Trees.JoinBudget -/
section

/-!
# Joining disjoint starting sets through one linking set

An endpoint can be charged to only one partition. A deleted interior
vertex can affect all partitions. For that charge we retain each
partition's own node size and upper degree bound.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open Chvatal.Join (Respects ToughOn blocked Together)
open scoped Classical

variable {V A K : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {L P X Y : Finset V} {c : V → A} {b : V → V} {m m₀ f : ℕ} {t μ α lam β : ℝ}

/-- The two directions of the degree comparison count, respectively,
unrepresented linking vertices and vertices in absent nodes. -/
theorem disjoint_bound [DecidableEq A] (hd : Disjoint P L) (hx : X ⊆ P) (hy : Y ⊆ L)
    (hsub : F ≤ G) (ht : 0 < t) (htough : ToughOn G L t)
    (hm : 0 < m₀) (hmm : m₀ ≤ m) (large : Large P m b)
    (hf : 0 < f) (hμ : 0 < μ) (hlam : 0 < lam)
    (loP : ∀ v ∈ L, μ * f ≤ ((offers F P v).card : ℝ))
    (hiP : ∀ v ∈ L, ((offers F P v).card : ℝ) ≤ α * f)
    (loL : ∀ v ∈ P, lam * f ≤ ((offers F L v).card : ℝ))
    (hiL : ∀ v ∈ P, ((offers F L v).card : ℝ) ≤ β * f)
    (hc : Respects G P L X Y c)
    (hb : ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y) :
    ((P.image c).card : ℝ) ≤ 1 + ((β / μ / t + 1 / m₀) * X.card +
      (1 / t + (1 / lam) * (α / m)) * Y.card) := by
  obtain ⟨D,hD,hbad⟩ := represented hsub ht htough hc
  rw [disjoint_iff_inter_eq_empty.mp (hd.mono_left hx),card_empty,Nat.cast_zero,zero_add] at hD
  have hn : ∀ u ∈ P, c u ∉ D → u ∈ X ∪ blocked F P L Y := by
    intro u hu h
    by_cases huX : u ∈ X
    · exact mem_union_left _ huX
    refine mem_union_right _ (mem_filter.mpr ⟨hu,?_⟩)
    intro v hv
    exact (hbad u hu h huX).2 v hv (fun hvP ↦
      disjoint_left.mp hd hvP (mem_filter.mp hv).1)
  have he := blocked_ratio hf hμ hx loP hiL
  have hi := blocked_ratio hf hlam hy loL hiP
  have hu : ((X ∪ blocked F P L Y).card : ℝ) ≤ (X.card : ℝ) + α * Y.card / lam := by
    apply le_trans _ (add_le_add (le_refl _) hi)
    exact_mod_cast card_union_le X (blocked F P L Y)
  have hl := charge_missing (hm.trans_le hmm) large D hb hn
  calc
    _ ≤ 1 + ((Y.card : ℝ) + β * X.card / μ) / t +
        ((X.card : ℝ) + α * Y.card / lam) / m :=
      hl.trans (add_le_add (hD.trans (add_le_add (le_refl _)
        (div_le_div_of_nonneg_right (add_le_add (le_refl _) he) ht.le)))
        (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)))
    _ ≤ 1 + ((Y.card : ℝ) + β * X.card / μ) / t +
        ((X.card : ℝ) / m₀ + α * Y.card / lam / m) := by
      rw [add_div (X.card : ℝ)]
      exact add_le_add (le_refl _) (add_le_add (div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmm)) (le_refl _))
    _ = _ := by ring

variable [Fintype K] {a : K → ℝ} {size : K → ℕ}

lemma disjoint_total (ht : 0 < t) (hμ : 0 < μ) (hlam : 0 < lam) (hβ : 0 ≤ β)
    (ha : ∀ k, 0 ≤ a k)
    (hcost : 4 * (((Fintype.card K : ℝ) + β / μ) / t + 1 / m₀ +
      (1 / lam) * (∑ k, a k / size k)) ≤ 1)
    (u : K → ℝ) {v h : ℝ} (hh : 0 ≤ h) (hu : (∑ k, u k) ≤ 4 * h) (hv : v ≤ 4 * h) :
    (∑ k, ((β / μ / t + 1 / m₀) * u k + (1 / t + (1 / lam) * (a k / size k)) * v)) ≤ h := by
  have hsum : 0 ≤ ∑ k, a k / size k :=
    sum_nonneg fun k _ ↦ div_nonneg (ha k) (Nat.cast_nonneg _)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib, ← mul_sum, sum_const,
    card_univ,nsmul_eq_mul]
  calc
    _ ≤ (β / μ / t + 1 / m₀) * (4 * h) +
        ((Fintype.card K : ℝ) * (1 / t) + (1 / lam) * (∑ k, a k / size k)) * (4 * h) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = (4 * (((Fintype.card K : ℝ) + β / μ) / t + 1 / m₀ +
        (1 / lam) * (∑ k, a k / size k))) * h := by ring
    _ ≤ h := (mul_le_mul_of_nonneg_right hcost hh).trans (one_mul h).le

theorem Diagram.disjoint_ready (D : Diagram V K)
    (hL : ∀ k, D.L k = L) (hd : Pairwise fun i j ↦ Disjoint (D.P i) (D.P j))
    (hp : ∀ k, Disjoint (D.P k) L)
    (hplain : ∀ k p q, D.allowed k p q ↔ q = fun _ ↦ ∅) (hlists : D.lists = ∅)
    (hsub : F ≤ D.G) (ht : 0 < t) (htough : ToughOn D.G L t)
    (hm : 0 < m₀) (hmm : ∀ k, m₀ ≤ size k) (large : ∀ k, Large (D.P k) (size k) (D.b k))
    (hf : 0 < f) (hμ : 0 < μ) (hlam : 0 < lam) (hβ : 0 ≤ β) (ha : ∀ k, 0 ≤ a k)
    (loP : ∀ k, ∀ v ∈ L, μ * f ≤ ((offers F (D.P k) v).card : ℝ))
    (hiP : ∀ k, ∀ v ∈ L, ((offers F (D.P k) v).card : ℝ) ≤ a k * f)
    (loL : ∀ k, ∀ v ∈ D.P k, lam * f ≤ ((offers F L v).card : ℝ))
    (hiL : ∀ k, ∀ v ∈ D.P k, ((offers F L v).card : ℝ) ≤ β * f)
    (hcost : 4 * (((Fintype.card K : ℝ) + β / μ) / t + 1 / m₀ +
      (1 / lam) * (∑ k, a k / size k)) ≤ 1) :
    D.Ready := by
  intro H
  let u (k : K) : ℝ := (D.lostEnds H ∩ D.P k).card
  let v : ℝ := (D.lostInside H ∩ L).card
  refine ⟨fun k ↦ (β / μ / t + 1 / m₀) * u k +
    (1 / t + (1 / lam) * (a k / size k)) * v,?_,?_,?_⟩
  · intro k
    have := ha k
    unfold u v
    positivity
  · refine disjoint_total ht hμ hlam hβ ha hcost u (by positivity) ?_ ?_
    · exact (marked_sum (L := D.P) (fun _ _ h ↦ hd h) _).trans
        (by exact_mod_cast D.lostEnds_size H)
    · have hsize := D.lostInside_size (d := 0) (by simp [hlists,Together]) H
      rw [add_zero,mul_one] at hsize
      exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (by exact_mod_cast hsize)
  · intro k
    have hc := D.remaining_respects H k (D.plain H hplain)
    rw [hL] at hc
    exact disjoint_bound (hp k) inter_subset_right inter_subset_right hsub ht htough
      hm (hmm k) (large k) hf hμ hlam (loP k) (hiP k) (loL k) (hiL k) hc
      (fun _ hx _ hy hb ↦ congrArg _ (D.node_eq k hx hy hb))

end Chvatal.V49.Quant

end

/- Chvatal.V49.Trees.Law -/
section

/-!
# The independent choices for the trees inside the base

The two Boolean choices at a root carry half of the first layer's
mass each. Forgetting the Boolean choice recovers the original test
on that layer. The other five layers remain individual outcomes.
-/

namespace Chvatal.V49.Quant.Trees

open Finset LocalLemma
open scoped Classical

noncomputable section

abbrev Original := Bool ⊕ Fin 15 × Fin 6
abbrev Split := Option (Fin 15 × Bool)
abbrev Pick := Bool ⊕ Fin 15 × (Bool ⊕ Fin 5)

def a (r : Fin 6) : ℝ := if r.val = 0 then 1/8000 else 1.56*3.12^(r.val-1)/8000

def price : Original → ℝ
  | .inl false => 0.4
  | .inl true => 1/8
  | .inr (_,r) => a r

def p : Pick → ℝ
  | .inl false => 0.4
  | .inl true => 1/8
  | .inr (_, .inl _) => 1/16000
  | .inr (_, .inr j) => a j.succ

def atom : Split → Pick
  | none => .inl true
  | some (i,b) => .inr (i,.inl b)

def picks : Original → Finset Pick
  | .inl b => {.inl b}
  | .inr (i,r) => Fin.cases {.inr (i,.inl false),.inr (i,.inl true)}
      (fun j ↦ {.inr (i,.inr j)}) r

variable {V I J K : Type*} [DecidableEq V]

def classSet (Y : Pick → Finset V) (c : Original) := (picks c).biUnion Y

def part (Y : Pick → Finset V) (c : Split) := Y (atom c)

structure Draw (B : Finset V) (S : I → Finset V) (H : J → Finset V)
    (R : K → Finset V) (Y : Pick → Finset V) : Prop where
  subset : ∀ c, classSet Y c ⊆ B
  disjoint : Pairwise (fun i j ↦ Disjoint (classSet Y i) (classSet Y j))
  separate : Pairwise (fun i j ↦ Disjoint (Y i) (Y j))
  primary : ∀ i c, 0.92*price c*(S i).card ≤ (((S i) ∩ classSet Y c).card : ℝ) ∧
    (((S i) ∩ classSet Y c).card : ℝ) ≤ 1.08*price c*(S i).card
  secondary : ∀ j c, p (atom c)*(H j).card / 4 ≤ (((H j) ∩ part Y c).card : ℝ)
  reserve : ∀ k, 5 ≤ ((R k) ∩ classSet Y (.inl false)).card

lemma a_lower (r : Fin 6) : 1/8000 ≤ a r := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [a]

lemma price_lower (c : Original) : 1/8000 ≤ price c := by
  rcases c with (_|⟨_,r⟩)
  · rename_i b
    cases b <;> norm_num [price]
  · exact a_lower r

lemma atom_lower (c : Split) : 1/16000 ≤ p (atom c) := by
  rcases c with (_|⟨_,_⟩) <;> norm_num [atom,p]

lemma mass (c : Original) : ∑ z ∈ picks c, p z = price c := by
  rcases c with (b|⟨i,r⟩)
  · cases b <;> simp [picks,p,price]
  · cases r using Fin.cases with
    | zero => norm_num [picks,p,price,a]
    | succ r => simp [picks,p,price]

lemma nonneg (z : Pick) : 0 ≤ p z := by
  rcases z with (b|⟨_,_|j⟩)
  · cases b <;> norm_num [p]
  · norm_num [p]
  · exact le_trans (by norm_num) (a_lower j.succ)

lemma total : ∑ z : Pick, p z ≤ 1 := by
  have he : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  norm_num [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,he,p,a,nsmul_eq_mul]

def weight (B : Finset V) (x : V) (z : Pick) := if x ∈ B then p z else 0

def law (B : Finset V) : ProductLaw (fun _ : V ↦ Option Pick) where
  mass v := fun
    | none => 1 - ∑ z, weight B v z
    | some z => weight B v z
  nonneg := by
    rintro v (_|z)
    · apply sub_nonneg.mpr
      by_cases hv : v ∈ B
      · simpa only [weight,ite_eq_left hv] using total
      · simp [weight,hv]
    · by_cases hv : v ∈ B
      · simpa only [weight,ite_eq_left hv] using nonneg z
      · simp [weight,hv]
  total := by intro v; rw [Fintype.sum_option]; simp

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Draw -/
section

/-!
# Counting the entries of a tree test

A test uses a set of outcomes, either a singleton or both halves
of a root layer. Its success probability is the total mass of these
outcomes at every vertex of the list.
-/

namespace Chvatal.V49.Quant.Trees

open Finset LocalLemma Modules.Probabilities
open scoped Classical

noncomputable section

def original : Pick → Original
  | .inl b => .inl b
  | .inr (i,.inl _) => .inr (i,0)
  | .inr (i,.inr r) => .inr (i,r.succ)

lemma forget {z : Pick} {c : Original} (h : z ∈ picks c) : original z = c := by
  rcases c with (b|⟨i,r⟩)
  · simp [picks] at h
    subst z
    rfl
  · cases r using Fin.cases with
    | zero =>
      simp [picks] at h
      rcases h with rfl|rfl <;> rfl
    | succ r =>
      simp [picks] at h
      subst z
      rfl

variable {V : Type*} [DecidableEq V] (B S : Finset V) (U : Finset Pick)

def selected (u : V → Option Pick) (z : Pick) := color z B u

omit [DecidableEq V] in
lemma selected_separate (u : V → Option Pick) :
    Pairwise (fun i j ↦ Disjoint (selected B u i) (selected B u j)) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj ↦ h (Option.some.inj
    ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

lemma class_subset (u : V → Option Pick) (c : Original) : classSet (selected B u) c ⊆ B := by
  intro x hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).1

lemma class_disjoint (u : V → Option Pick) :
    Pairwise (fun i j ↦ Disjoint (classSet (selected B u) i) (classSet (selected B u) j)) := by
  intro i j h
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hi
  obtain ⟨w,hw,hy⟩ := mem_biUnion.mp hj
  have he : z = w := Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  exact h ((forget hz).symm.trans ((congrArg original he).trans (forget hw)))

def g (v : V) (y : Option Pick) : ℝ := if v ∈ S ∧ ∃ z ∈ U, y = some z then 1 else 0

lemma g_nonneg (v : V) (y : Option Pick) : 0 ≤ g S U v y := by
  unfold g
  split <;> norm_num

lemma g_le (v : V) (y : Option Pick) : g S U v y ≤ 1 := by
  unfold g
  split <;> norm_num

variable {B S}

lemma coordinate (h : S ⊆ B) {v : V} (hv : v ∈ S) :
    ∑ y, (law B).mass v y * g S U v y = ∑ z ∈ U, p z := by
  rw [Fintype.sum_option]
  simp [law,g,hv,weight,h hv]

variable [Fintype V]

lemma mean (h : S ⊆ B) : (law B).mean (g S U) = (∑ z ∈ U, p z)*S.card := by
  have he (v : V) : ∑ y, (law B).mass v y * g S U v y =
      if v ∈ S then ∑ z ∈ U, p z else 0 := by
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv, coordinate U h hv]
    · simp [g,hv]
  have hs : univ.filter (fun v ↦ v ∈ S) = S := by ext; simp
  unfold ProductLaw.mean
  rw [sum_congr rfl (fun v _ ↦ he v),← sum_filter,hs]
  simp [mul_comm,nsmul_eq_mul]

lemma tally (h : S ⊆ B) (u : V → Option Pick) :
    ∑ v, g S U v (u v) = ((S ∩ U.biUnion (selected B u)).card : ℝ) := by
  have he : univ.filter (fun x ↦ x ∈ S ∧ ∃ z ∈ U, u x = some z) =
      S ∩ U.biUnion (selected B u) := by
    ext x
    by_cases hx : x ∈ S
    · simp [selected,color,hx,h hx]
    · simp [hx]
  unfold g
  rw [← sum_filter,he]
  simp

lemma depends (S : Finset V) (t : ℝ → Prop) :
    Depends {u : V → Option Pick | t (∑ v, g S U v (u v))} S := by
  intro u w hw
  have he : ∑ v, g S U v (u v) = ∑ v, g S U v (w v) := by
    refine sum_congr rfl ?_
    intro v _
    by_cases hv : v ∈ S
    · rw [hw v hv]
    · simp [g,hv]
  simp only [Set.mem_ofPred_eq,he]

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Tests -/
section

/-!
# The local lemma inside the first reserve

One event for each side of the degree tests gives at most
(2·92+31)f₀+1 events at a vertex. There is still room to use
the same exponential weight for every event.
-/

namespace Chvatal.V49.Quant.Trees

open Real Finset LocalLemma
open scoped Classical

noncomputable section

variable {V I J K O Q : Type*} [DecidableEq V] [Fintype I] [Fintype J] [Fintype K]
    [Fintype O] [Fintype Q]

lemma repeated (S : I → Finset V) {a d : ℕ} (hd : Fintype.card O ≤ d)
    (hi : ∀ x, (testsAt S x).card ≤ a) (x : V) :
    (testsAt (fun i : I × O ↦ S i.1) x).card ≤ a*d := by
  have he : testsAt (fun i : I × O ↦ S i.1) x = (testsAt S x) ×ˢ (univ : Finset O) := by
    ext z
    simp [testsAt]
  rw [he,card_product,card_univ]
  exact Nat.mul_le_mul (hi x) hd

lemma light : exp (-49) ≤ 1 / (10:ℝ)^21 := by
  rw [exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h := pow_le_pow_left₀ (by norm_num) Sampling.exp_lower 49
  rw [← exp_nat_mul] at h
  norm_num at h
  exact le_trans (by norm_num) h

variable [Fintype V] {Y : V → Type*} [∀ v, Fintype (Y v)] (D : ProductLaw Y)

lemma avoidance (S : I → Finset V) (bad : I → Set (∀ v, Y v))
    (hs : ∀ i, (S i).card ≤ f₀)
    (hi : ∀ x, (testsAt S x).card ≤ f₀*184 + (f₀*31 + 1))
    (hd : ∀ i, Depends (bad i) (S i))
    (hp : ∀ i, D.law.prob (bad i) ≤ exp (-51)) :
    ∃ u : ∀ v, Y v, ∀ i, u ∉ bad i := by
  have hl (x : V) : load S (fun _ ↦ exp (-49)) x ≤ 0.0000000005 := by
    rw [Sampling.uniform_load]
    exact (mul_le_mul (Nat.cast_le.mpr (hi x)) light (exp_pos _).le
      (by positivity)).trans (by norm_num [f₀])
  have ha : 0 < D.law.prob (avoid bad univ) := by
    refine D.of_uniform_incidence hd (fun _ ↦ (exp_pos _).le)
      (fun _ ↦ light.trans (by norm_num)) hl ?_
    intro i
    rw [← exp_add]
    refine (hp i).trans (exp_le_exp.mpr ?_)
    have h : ((S i).card:ℝ) ≤ 10^9 := by exact_mod_cast hs i
    linarith only [h]
  obtain ⟨u,h⟩ := D.law.nonempty_of_pos ha
  exact ⟨u,fun i ↦ h i (mem_univ _)⟩

theorem simultaneous (S : I → Finset V) (H : J → Finset V) (R : K → Finset V)
    (badS : I → O → Bool → Set (∀ v, Y v)) (badH : J → Q → Set (∀ v, Y v))
    (badR : K → Set (∀ v, Y v)) (ho : Fintype.card O ≤ 92) (hq : Fintype.card Q ≤ 31)
    (hs : ∀ i, (S i).card ≤ f₀) (hh : ∀ j, (H j).card ≤ f₀) (hr : ∀ k, (R k).card ≤ f₀)
    (isin : ∀ x, (testsAt S x).card ≤ f₀) (ih : ∀ x, (testsAt H x).card ≤ f₀)
    (ir : ∀ x, (testsAt R x).card ≤ 1)
    (ds : ∀ i o b, Depends (badS i o b) (S i))
    (dh : ∀ j a, Depends (badH j a) (H j)) (dr : ∀ k, Depends (badR k) (R k))
    (ps : ∀ i o b, D.law.prob (badS i o b) ≤ exp (-51))
    (ph : ∀ j a, D.law.prob (badH j a) ≤ exp (-51))
    (pr : ∀ k, D.law.prob (badR k) ≤ exp (-51)) :
    ∃ u : ∀ v, Y v, (∀ i o b, u ∉ badS i o b) ∧ (∀ j a, u ∉ badH j a) ∧
      ∀ k, u ∉ badR k := by
  let U := Sum.elim (fun i : I × O × Bool ↦ S i.1)
    (Sum.elim (fun j : J × Q ↦ H j.1) R)
  let bad := Sum.elim (fun i : I × O × Bool ↦ badS i.1 i.2.1 i.2.2)
    (Sum.elim (fun j : J × Q ↦ badH j.1 j.2) badR)
  have he : Fintype.card (O × Bool) ≤ 184 := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have size : ∀ i, (U i).card ≤ f₀ := by
    rintro (i|j|k)
    · exact hs _
    · exact hh _
    · exact hr _
  have inc : ∀ x, (testsAt U x).card ≤ f₀*184 + (f₀*31 + 1) :=
    sum_load _ _ (repeated S he isin) (sum_load _ _ (repeated H hq ih) ir)
  have dep : ∀ i, Depends (bad i) (U i) := by
    rintro (⟨i,o,b⟩|⟨j,a⟩|k)
    · exact ds i o b
    · exact dh j a
    · exact dr k
  have prob : ∀ i, D.law.prob (bad i) ≤ exp (-51) := by
    rintro (⟨i,o,b⟩|⟨j,a⟩|k)
    · exact ps i o b
    · exact ph j a
    · exact pr k
  obtain ⟨u,h⟩ := avoidance D U bad size inc dep prob
  exact ⟨u,fun i o b ↦ h (.inl (i,o,b)),fun j a ↦ h (.inr (.inl (j,a))),
    fun k ↦ h (.inr (.inr k))⟩

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Tails -/
section

/-!
# Probability bounds for the trees in Stage 8

For the long rows the five percent estimates already give the required
margin. For the reserve rows we retain the product of the individual
exponential moments. Each of the 145 listed coordinates contributes
at most 0.62, so the resulting bound pays for the lower-tail test at four.
-/

namespace Chvatal.V49.Trees

open Real Finset LocalLemma

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {Y : V → Type*}
    [∀ v, Fintype (Y v)] (D : ProductLaw Y) (g : ∀ v, Y v → ℝ)
    (hg : ∀ v y, 0 ≤ g v y) (hg' : ∀ v y, g v y ≤ 1)
    {A : Set (∀ v, Y v)}

include hg hg' in
lemma upper (hm : 0.618*10^9/8000 ≤ D.mean g)
    (ha : ∀ u ∈ A, 1.08 * D.mean g ≤ ∑ v, g v (u v)) :
    D.law.prob A ≤ exp (-51) := by
  refine (Sampling.upper D g hg hg' (μ := D.mean g) (by linarith only [hm]) le_rfl
    (A := A) ?_).trans (exp_le_exp.mpr ?_)
  · intro u hu
    linarith only [ha u hu,hm]
  · linarith only [hm]

include hg hg' in
lemma lower (hm : 0.618*10^9/8000 ≤ D.mean g)
    (ha : ∀ u ∈ A, ∑ v, g v (u v) ≤ 0.92 * D.mean g) :
    D.law.prob A ≤ exp (-51) := by
  refine (Sampling.lower D g hg hg' (μ := D.mean g) (by linarith only [hm]) le_rfl
    (A := A) ?_).trans (exp_le_exp.mpr ?_)
  · intro u hu
    linarith only [ha u hu,hm]
  · linarith only [hm]

include hg hg' in
lemma outer (hm : 10^9/2880000 ≤ D.mean g)
    (ha : ∀ u ∈ A, ∑ v, g v (u v) ≤ D.mean g / 4) :
    D.law.prob A ≤ exp (-51) := by
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [Sampling.exp_lower]
  refine (D.tilted_bound g hg hg' (-1) (-D.mean g/4) A ?_).trans (exp_le_exp.mpr ?_)
  · intro u hu
    linarith only [ha u hu]
  · linarith only [hm,mul_le_mul_of_nonneg_right he
      (show 0 ≤ D.mean g by linarith only [hm])]

private lemma short_tilt : exp (-3) ≤ 0.05 := by
  have hh := pow_le_pow_left₀ (by norm_num) Sampling.exp_lower 3
  rw [← exp_nat_mul] at hh
  norm_num at hh
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

private lemma short_cost : (0.62 : ℝ) ≤ exp (-0.45) := by
  have hh : exp 0.45 ≤ 1.6 := by
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  linarith only [hh]

private lemma short_chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp (-3 * x) ≤ 1 - 0.95*x := by
  have tangent (t : ℝ) : exp (-3*x) * (t - (-3*x) + 1) ≤ exp t := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le) ?_
    rw [← exp_add, show -3*x + (t - -3*x) = t by ring]
  have h₀ := mul_le_mul_of_nonneg_left (tangent 0) (sub_nonneg.mpr hx')
  have h₁ := mul_le_mul_of_nonneg_left ((tangent (-3)).trans short_tilt) hx
  rw [exp_zero] at h₀
  nlinarith only [h₀,h₁]

omit [Fintype V] [DecidableEq V] in
include hg hg' in
private lemma short_coordinate (v : V) :
    ∑ y, D.mass v y * exp (-3 * g v y) ≤ 1 - 0.95 * ∑ y, D.mass v y * g v y := by
  calc
    _ ≤ ∑ y, (D.mass v y - 0.95 * (D.mass v y * g v y)) := by
      refine sum_le_sum ?_
      intro y _
      refine (mul_le_mul_of_nonneg_left (short_chord (hg v y) (hg' v y))
        (D.nonneg v y)).trans_eq ?_
      ring
    _ = _ := by rw [sum_sub_distrib, D.total, ← mul_sum]

include hg hg' in
lemma reserve (S : Finset V) (hs : S.card = 145)
    (hm : ∀ v ∈ S, 0.4 ≤ ∑ y, D.mass v y * g v y)
    (ha : ∀ u ∈ A, ∑ v, g v (u v) ≤ 4) :
    D.law.prob A ≤ exp (-51) := by
  classical
  let f (v : V) (y : Y v) := D.mass v y * exp (-3 * g v y)
  have hc (v : V) : ∑ y, f v y ≤ if v ∈ S then exp (-0.45) else 1 := by
    refine (short_coordinate D g hg hg' v).trans ?_
    split
    next hv => linarith only [hm v hv,short_cost]
    next =>
      have h : 0 ≤ ∑ y, D.mass v y * g v y :=
        sum_nonneg fun y _ ↦ mul_nonneg (D.nonneg v y) (hg v y)
      linarith only [h]
  apply le_of_mul_le_mul_right _ (exp_pos (-12))
  change (∑ u, if u ∈ A then D.weight u else 0) * exp (-12) ≤ _
  calc
    _ ≤ ∑ u, D.weight u * exp (-3 * ∑ v, g v (u v)) := by
      rw [sum_mul]
      refine sum_le_sum ?_
      intro u _
      split
      next hu =>
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ha u hu]))
          (D.weight_nonneg u)
      next =>
        rw [zero_mul]
        exact mul_nonneg (D.weight_nonneg _) (exp_pos _).le
    _ = ∑ u : ∀ v, Y v, ∏ v, f v (u v) := by
      refine sum_congr rfl ?_
      intro u _
      rw [ProductLaw.weight, mul_sum, exp_sum, ← prod_mul_distrib]
    _ ≤ ∏ v, if v ∈ S then exp (-0.45) else 1 := by
      rw [← Fintype.prod_sum]
      exact prod_le_prod₀ (fun v _ ↦ sum_nonneg fun y _ ↦
        mul_nonneg (D.nonneg v y) (exp_pos _).le) fun v _ ↦ hc v
    _ ≤ exp (-51) * exp (-12) := by
      have hh : univ.filter (fun v ↦ v ∈ S) = S := by ext; simp
      rw [← prod_filter, hh, prod_const, hs, ← exp_nat_mul, ← exp_add, exp_le_exp]
      norm_num

end

end Chvatal.V49.Trees

end

/- Chvatal.V49.Trees.Choice -/
section

/-!
# Choosing all the tree layers at once

The two tails of a layer count are separate events. The tests on
the ambient factor require only a lower bound. On a reserve list
the excluded event is that at most four entries have been chosen.
-/

namespace Chvatal.V49.Quant.Trees

open Finset LocalLemma
open scoped Classical

noncomputable section

variable {V I J K : Type*} [Fintype V] [DecidableEq V] {B S : Finset V}

def primaryBad (S : Finset V) (c : Original) (b : Bool) : Set (V → Option Pick) :=
  if b then {u | 1.08*(price c*S.card) < ∑ v, g S (picks c) v (u v)}
  else {u | ∑ v, g S (picks c) v (u v) < 0.92*(price c*S.card)}

def secondaryBad (S : Finset V) (c : Split) : Set (V → Option Pick) :=
  {u | ∑ v, g S {atom c} v (u v) < p (atom c)*S.card / 4}

def reserveBad (S : Finset V) : Set (V → Option Pick) :=
  {u | ∑ v, g S (picks (.inl false)) v (u v) ≤ 4}

lemma primary_prob (hs : S ⊆ B) (hn : 618*f₀ ≤ 1000*S.card) (c : Original) (b : Bool) :
    (law B).law.prob (primaryBad S c b) ≤ Real.exp (-51) := by
  have he : (law B).mean (g S (picks c)) = price c*S.card := by
    rw [mean _ hs,mass]
  have hm : 0.618*10^9/8000 ≤ (law B).mean (g S (picks c)) := by
    rw [he]
    have h : 618*(10:ℝ)^9 ≤ 1000*S.card := by exact_mod_cast hn
    linarith only [h,mul_le_mul_of_nonneg_right (price_lower c) (Nat.cast_nonneg S.card)]
  cases b
  · refine V49.Trees.lower (law B) _ (g_nonneg _ _) (g_le _ _) hm ?_
    intro u hu
    rw [he]
    exact le_of_lt hu
  · refine V49.Trees.upper (law B) _ (g_nonneg _ _) (g_le _ _) hm ?_
    intro u hu
    rw [he]
    exact le_of_lt hu

lemma secondary_prob (hs : S ⊆ B) (hn : f₀ ≤ 180*S.card) (c : Split) :
    (law B).law.prob (secondaryBad S c) ≤ Real.exp (-51) := by
  have he : (law B).mean (g S {atom c}) = p (atom c)*S.card := by
    rw [mean _ hs,sum_singleton]
  have hm : 10^9/2880000 ≤ (law B).mean (g S {atom c}) := by
    rw [he]
    have h : (10:ℝ)^9 ≤ 180*S.card := by exact_mod_cast hn
    linarith only [h,mul_le_mul_of_nonneg_right (atom_lower c) (Nat.cast_nonneg S.card)]
  refine V49.Trees.outer (law B) _ (g_nonneg _ _) (g_le _ _) hm ?_
  intro u hu
  rw [he]
  exact le_of_lt hu

lemma reserve_prob (hs : S ⊆ B) (hn : S.card = 145) :
    (law B).law.prob (reserveBad S) ≤ Real.exp (-51) := by
  refine V49.Trees.reserve (law B) (g S (picks (.inl false))) (g_nonneg _ _) (g_le _ _)
    S hn ?_ (fun _ hu ↦ hu)
  intro v hv
  rw [coordinate _ hs hv,mass]
  exact le_rfl

variable [Fintype I] [Fintype J] [Fintype K]

theorem choose (B : Finset V) (S : I → Finset V) (H : J → Finset V) (R : K → Finset V)
    (sS : ∀ i, S i ⊆ B) (sH : ∀ j, H j ⊆ B) (sR : ∀ k, R k ⊆ B)
    (nS : ∀ i, 618*f₀ ≤ 1000*(S i).card) (nH : ∀ j, f₀ ≤ 180*(H j).card)
    (nR : ∀ k, (R k).card = 145)
    (hs : ∀ i, (S i).card ≤ f₀) (hh : ∀ j, (H j).card ≤ f₀)
    (isin : ∀ x, (testsAt S x).card ≤ f₀) (ih : ∀ x, (testsAt H x).card ≤ f₀)
    (ir : ∀ x, (testsAt R x).card ≤ 1) :
    ∃ Y : Pick → Finset V, Draw B S H R Y := by
  have ds (i) (c) (b) : Depends (primaryBad (S i) c b) (S i) := by
    cases b
    · exact depends (picks c) (S i) (fun x ↦ x < 0.92*(price c*(S i).card))
    · exact depends (picks c) (S i) (fun x ↦ 1.08*(price c*(S i).card) < x)
  have dh (j) (c) : Depends (secondaryBad (H j) c) (H j) :=
    depends {atom c} (H j) (fun x ↦ x < p (atom c)*(H j).card / 4)
  have dr (k) : Depends (reserveBad (R k)) (R k) :=
    depends (picks (.inl false)) (R k) (fun x ↦ x ≤ 4)
  obtain ⟨u,h₁,h₂,h₃⟩ := simultaneous (law B) S H R (fun i ↦ primaryBad (S i))
    (fun j ↦ secondaryBad (H j)) (fun k ↦ reserveBad (R k))
    (by simp [Original]) (by simp [Split]) hs hh (fun k ↦ by rw [nR]; decide)
    isin ih ir ds dh dr (fun i ↦ primary_prob (sS i) (nS i))
    (fun j ↦ secondary_prob (sH j) (nH j)) (fun k ↦ reserve_prob (sR k) (nR k))
  refine ⟨selected B u,class_subset B u,class_disjoint B u,selected_separate B u,?_,?_,?_⟩
  · intro i c
    unfold classSet
    rw [← tally _ (sS i) u,mul_assoc,mul_assoc]
    exact ⟨le_of_not_gt (h₁ i c false),le_of_not_gt (h₁ i c true)⟩
  · intro j c
    have he := tally {atom c} (sH j) u
    rw [singleton_biUnion] at he
    unfold part
    rw [← he]
    exact le_of_not_gt (h₂ j c)
  · intro k
    have h : (4:ℝ) < ∑ v, g (R k) (picks (.inl false)) v (u v) :=
      lt_of_not_ge (h₃ k)
    rw [tally _ (sR k) u] at h
    have hh : 4 < ((R k) ∩ classSet (selected B u) (.inl false)).card := by exact_mod_cast h
    exact hh

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Rows -/
section

/-!
# The two factors and the disjoint lists inside the first reserve

A vertex from the ambient graph and a vertex from the selected set
index different rows. Pulling back the ambient row preserves its
cardinality and does not increase its incidence at a vertex.
-/

namespace Chvatal.V49.Quant.Host

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V}
    {A : Levels V} {P B : Finset V} {x y : V} (H : Host G F P B x y)

def localRows := offers H.factor H.base
def globalRows (v : V) := part (inclusion P) (offers F P v) ∩ H.base

omit [Fintype V] in
lemma local_lower (v : On P) : 618*f₀ ≤ 1000*(H.localRows v).card :=
  (H.factor_bounds v).2.1

omit [Fintype V] in
lemma local_upper (v : On P) : (H.localRows v).card ≤ f₀ := by
  refine (card_le_card (filter_subset_filter _ (subset_univ H.base))).trans ?_
  exact (factor_card H.degree v).le

omit [Fintype V] in
lemma local_load (v : On P) : (testsAt H.localRows v).card ≤ f₀ :=
  factor_to H.degree H.base v

lemma global_upper (hd : ∀ v, (F.neighborSet v).ncard = f₀) (v : V) :
    (H.globalRows v).card ≤ f₀ := by
  refine (card_le_card inter_subset_left).trans ((restrict_size _ _).trans ?_)
  exact (card_le_card (filter_subset_filter _ (subset_univ P))).trans (factor_card hd v).le

lemma global_load (hd : ∀ v, (F.neighborSet v).ncard = f₀) (z : On P) :
    (testsAt H.globalRows z).card ≤ f₀ := by
  refine (card_le_card ?_).trans (pull_load (inclusion P) _ (factor_to hd P) z)
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (mem_filter.mp hv).2).1⟩

omit [Fintype V] in
lemma global_count (v : V) (W : Finset (On P)) (hw : W ⊆ H.base) :
    (H.globalRows v ∩ W).card = (offers F (W.image (inclusion P)) v).card := by
  have hu : offers F P v ⊆ scope (inclusion P) := by
    rw [incl_scope]
    exact filter_subset _ _
  unfold globalRows
  rw [inter_assoc,inter_eq_right.mpr hw,pull_inter hu]
  congr 1
  ext z
  constructor
  · intro h
    obtain ⟨h,hz⟩ := mem_inter.mp h
    exact mem_filter.mpr ⟨hz,(mem_filter.mp h).2⟩
  · intro h
    obtain ⟨hz,he⟩ := mem_filter.mp h
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨?_,he⟩,hz⟩
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact w.property

lemma global_lower (h : FirstSet G A K F P) (v : V) :
    f₀ ≤ 180*(H.globalRows v).card := by
  have he := H.global_count v H.base (Subset.refl _)
  rw [inter_eq_left.mpr (show H.globalRows v ⊆ H.base from inter_subset_right)] at he
  rw [he]
  exact H.host_bound h v

end

end Chvatal.V49.Quant.Host

end

/- Chvatal.V49.Trees.Host -/
section

/-!
# Five children in the host, away from the endpoints

The same choice of sets will supply the starts of the sixteen trees.
All these sets lie outside the link reserve and avoid the marked pair.
-/

namespace Chvatal.V49.Quant.Host

open Finset SimpleGraph Modules ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G K F : SimpleGraph V}
    {A : Levels V} {P B : Finset V} {x y : V} (H : Host G F P B x y)

theorem draw_trees (h : FirstSet G A K F P) (hd : ∀ v, (F.neighborSet v).ncard = f₀) :
    ∃ Y : Trees.Pick → Finset (On P), Trees.Draw H.base H.localRows H.globalRows H.lists Y :=
  Trees.choose H.base H.localRows H.globalRows H.lists (fun _ ↦ filter_subset _ _)
    (fun _ ↦ inter_subset_right) H.free H.local_lower (H.global_lower h) H.size
    H.local_upper (H.global_upper hd) H.local_load (H.global_load hd) (reserve_load H.separate)

omit [Fintype V] in
lemma base_in : H.base.image (inclusion P) ⊆ P \ {x,y} := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  exact mem_sdiff.mpr ⟨z.property,fun h ↦ (mem_sdiff.mp hz).2
    (mem_union_right _ (mem_part.mpr h))⟩

variable {Y : Trees.Pick → Finset (On P)} (D : Trees.Draw H.base H.localRows H.globalRows H.lists Y)

include D in
omit [Fintype V] in
theorem five :
    Modules.Children G B ((Trees.classSet Y (.inl false)).image (inclusion P)) 5 := by
  choose! L hL he using fun v (hv : v ∈ B) ↦ exists_subset_card_eq (D.reserve ⟨v,hv⟩)
  refine ⟨fun v ↦ (L v).image (inclusion P),?_,?_⟩
  · intro v hv w hw hn
    have sep := H.separate (show (⟨v,hv⟩ : ↥B) ≠ ⟨w,hw⟩ from fun h ↦ hn (congrArg Subtype.val h))
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,hab⟩ := mem_image.mp hz'
    obtain rfl := (inclusion P).injective hab
    exact disjoint_left.mp sep (mem_inter.mp (hL v hv ha)).1 (mem_inter.mp (hL w hw hb)).1
  intro v hv
  refine ⟨(card_image_of_injective _ (inclusion P).injective).trans (he v hv),?_⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨hl,hu⟩ := mem_inter.mp (hL v hv ha)
  exact mem_filter.mpr ⟨mem_image_of_mem _ hu,H.adjacent ⟨v,hv⟩ a hl⟩

end

end Chvatal.V49.Quant.Host

end

/- Chvatal.V49.Trees.DrawParts -/
section

/-!
# The two halves of each root set

The split tests see the two parts individually and the parity set
unchanged. All these sets are pairwise disjoint inside the base.
-/

namespace Chvatal.V49.Quant.Trees

open Finset
open scoped Classical

noncomputable section

variable {V I J K : Type*} [DecidableEq V] {B : Finset V}
    {S : I → Finset V} {H : J → Finset V} {R : K → Finset V}

lemma roots (Y : Pick → Finset V) (i : Fin 15) :
    classSet Y (.inr (i,0)) = part Y (some (i,false)) ∪ part Y (some (i,true)) := by
  ext x
  simp [classSet,picks,part,atom]

lemma parity (Y : Pick → Finset V) : classSet Y (.inl true) = part Y none := by
  simp [classSet,picks,part,atom]

variable {Y : Pick → Finset V} (D : Draw B S H R Y)

include D in
lemma Draw.part_subset (c : Split) : part Y c ⊆ B := by
  rcases c with (_|⟨i,b⟩)
  · rw [← parity]
    exact D.subset _
  · have hh := D.subset (.inr (i,0))
    rw [roots,union_subset_iff] at hh
    cases b
    · exact hh.1
    · exact hh.2

include D in
lemma Draw.parts_disjoint : Pairwise (fun i j ↦ Disjoint (part Y i) (part Y j)) := by
  intro i j h
  apply D.separate (i := atom i) (j := atom j)
  intro he
  apply h
  rcases i with (_|⟨i,b⟩) <;> rcases j with (_|⟨j,c⟩) <;> simp_all [atom]

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Structure -/
section

/-!
# Five consecutive systems of children

Each vertex in the first layer has one child, and vertices of the
next four layers have two children. Disjointness of the layers
turns the five independent Hall assignments into one parent relation.
-/

namespace Chvatal.V49.Quant.Trees

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

def fan (j : Fin 5) : ℕ := if j = 0 then 1 else 2

variable {V : Type*} [DecidableEq V] {G F : SimpleGraph V} {U : Fin 6 → Finset V}

structure Layered (G : SimpleGraph V) (U : Fin 6 → Finset V) where
  apart : Pairwise fun i j ↦ Disjoint (U i) (U j)
  kids : V → Finset V
  unique : Pairwise fun x y ↦ Disjoint (kids x) (kids y)
  edge : ∀ {x y}, y ∈ kids x → G.Adj x y
  size : ∀ j : Fin 5, ∀ x ∈ U j.castSucc, (kids x).card = fan j
  next : ∀ j : Fin 5, ∀ x ∈ U j.castSucc, kids x ⊆ U j.succ
  last : ∀ x ∈ U 5, kids x = ∅

theorem layered (hfg : F ≤ G) (hd : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (h : ∀ j : Fin 5, Modules.Children F (U j.castSucc) (U j.succ) (fan j)) :
    Nonempty (Layered G U) := by
  unfold Modules.Children at h
  choose J disj good using h
  let K (x : V) := (univ.filter fun j : Fin 5 ↦ x ∈ U j.castSucc).biUnion fun j ↦ J j x
  have mem (x y : V) : y ∈ K x ↔ ∃ j : Fin 5, x ∈ U j.castSucc ∧ y ∈ J j x := by
    simp [K]
  have idx {x : V} {i j : Fin 6} (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    by_contra hn
    exact disjoint_left.mp (hd hn) hi hj
  have eq (j : Fin 5) (x : V) (hx : x ∈ U j.castSucc) : K x = J j x := by
    ext y
    rw [mem]
    constructor
    · rintro ⟨i, hi, hy⟩
      have hh := idx hi hx
      have he : i = j := Fin.ext (congrArg (fun z : Fin 6 ↦ z.val) hh)
      exact he ▸ hy
    · exact fun hy ↦ ⟨j, hx, hy⟩
  refine ⟨⟨hd, K, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y hne
    refine disjoint_left.mpr ?_
    intro z hx hy
    obtain ⟨i, hi, hz⟩ := (mem x z).mp hx
    obtain ⟨j, hj, hz'⟩ := (mem y z).mp hy
    have hh := idx (mem_filter.mp ((good i x hi).2 hz)).1
      (mem_filter.mp ((good j y hj).2 hz')).1
    have he : i = j := Fin.ext (Nat.succ.inj (congrArg Fin.val hh))
    subst j
    exact disjoint_left.mp (disj i hi hj hne) hz hz'
  · intro x y hy
    obtain ⟨i, hi, hh⟩ := (mem x y).mp hy
    exact hfg (mem_filter.mp ((good i x hi).2 hh)).2
  · intro j x hx
    rw [eq j x hx]
    exact (good j x hx).1
  · intro j x hx
    rw [eq j x hx]
    exact (good j x hx).2.trans (filter_subset _ _)
  · intro x hx
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨i, hi, _⟩ := (mem x y).mp hy
    have : i.val = 5 := congrArg Fin.val (idx hi hx)
    omega

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Hall -/
section

/-!
# Hall assignments in the six classes

In each consecutive pair of classes the lower bound on forward
degrees pays for one or two copies of the upper bound on backward
degrees. The two sides of the comparison use the same factor.
-/

namespace Chvatal.V49.Quant.Trees

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

variable {V J K : Type*} [DecidableEq V] {G F : SimpleGraph V} {B : Finset V}
    {H : J → Finset V} {R : K → Finset V} {Y : Pick → Finset V}

def layers (Y : Pick → Finset V) (i : Fin 15) (j : Fin 6) := classSet Y (.inr (i,j))

lemma fan_bound (j : Fin 5) :
    (fan j : ℝ) * (1.08*0.82*a j.castSucc) ≤ 0.92*0.618*a j.succ := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj with rfl|rfl|rfl|rfl|rfl <;> norm_num [fan,a]

namespace Draw

lemma secondary_lower {I : Type*} {S : I → Finset V} (D : Draw B S H R Y)
    (hh : ∀ j, f₀ ≤ 180 * (H j).card) (j : J) (c : Split) :
    ξ * f₀ ≤ (((H j) ∩ part Y c).card : ℝ) := by
  have hs : (f₀ : ℝ) ≤ 180 * (H j).card := by exact_mod_cast hh j
  have hp := mul_le_mul_of_nonneg_right (atom_lower c) (Nat.cast_nonneg (α := ℝ) (H j).card)
  have hf : (0 : ℝ) ≤ f₀ := Nat.cast_nonneg _
  unfold ξ
  linarith only [hs,hp,hf,D.secondary j c]

variable (D : Draw B (offers F B) H R Y)
    (hb : ∀ v, 618*f₀ ≤ 1000*(offers F B v).card ∧ 1000*(offers F B v).card ≤ 820*f₀)

include D hb in
lemma bounds (v : V) (c : Original) :
    0.92*0.618*price c*f₀ ≤ ((offers F (classSet Y c) v).card : ℝ) ∧
    ((offers F (classSet Y c) v).card : ℝ) ≤ 1.08*0.82*price c*f₀ := by
  have he : offers F B v ∩ classSet Y c = offers F (classSet Y c) v := by
    ext x
    simp only [offers,mem_inter,mem_filter]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨D.subset c h.1,h.2⟩,h.1⟩⟩
  have h := D.primary v c
  rw [he] at h
  have hlo : (618:ℝ)*f₀ ≤ 1000*(offers F B v).card := by exact_mod_cast (hb v).1
  have hhi : (1000:ℝ)*(offers F B v).card ≤ 820*f₀ := by exact_mod_cast (hb v).2
  have hp : 0 ≤ price c := le_trans (by norm_num) (price_lower c)
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left hlo hp]
  · linarith only [h.2,mul_le_mul_of_nonneg_left hhi hp]

include D hb in
lemma primary_lower (v : V) (c : Original) :
    0.000071*f₀ ≤ ((offers F (classSet Y c) v).card : ℝ) := by
  apply le_trans _ (D.bounds hb v c).1
  have h := price_lower c
  unfold f₀
  push_cast
  linarith only [h]

include D hb in
theorem layered (hg : F ≤ G) (i : Fin 15) : Nonempty (Layered G (layers Y i)) := by
  apply Trees.layered hg
  · intro j k hne
    exact D.disjoint (show (Sum.inr (i,j) : Original) ≠ .inr (i,k) by simpa using hne)
  intro j
  apply Modules.children
  intro X hx
  have hd : 0 < 1.08*0.82*a j.castSucc := by
    linarith only [a_lower j.castSucc]
  exact degree_hall (by norm_num [f₀] : 0 < f₀) hd (fan_bound j)
    (fun x _ ↦ (D.bounds hb x (.inr (i,j.succ))).1)
    (fun y _ ↦ (D.bounds hb y (.inr (i,j.castSucc))).2) hx

end Draw

end

end Chvatal.V49.Quant.Trees

end

/- Chvatal.V49.Trees.Starts -/
section

/-!
# Fifteen systems of six layers and a set for parity

All sets come from one assignment in the same reserve. The first
factor counts neighbours inside the host. The second count allows
any vertex of the whole graph, including a vertex outside the host.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

namespace Prepared

variable (P : Prepared G x y)

abbrev carrier := On P.reserves.host.selected
abbrev room := P.reserves.host.outside
abbrev localGraph := G.induce (↑P.reserves.host.selected : Set V)

structure Starts where
  Y : Trees.Pick → Finset P.carrier
  draw : Trees.Draw P.room.base P.room.localRows P.room.globalRows P.room.lists Y
  family : ∀ i : Fin 15, Trees.Layered P.localGraph (Trees.layers Y i)

theorem starts : Nonempty P.Starts := by
  obtain ⟨Y,hY⟩ := P.room.draw_trees P.reserves.host.first P.reserves.host.degree
  exact ⟨⟨Y,hY,fun i ↦ Classical.choice
    (hY.layered (fun v ↦ (P.room.factor_bounds v).2) P.room.sub i)⟩⟩

namespace Starts

variable {P} (T : P.Starts)

def zone := (Trees.classSet T.Y (.inl false)).image (inclusion P.reserves.host.selected)

lemma zone_subset : T.zone ⊆ P.reserves.host.selected \ {x,y} :=
  (image_mono (inclusion P.reserves.host.selected) (T.draw.subset _)).trans P.room.base_in

theorem children : Modules.Children G P.reserves.host.left T.zone 5 :=
  P.room.five T.draw

lemma inner (c : Trees.Original) (v : P.carrier) :
    0.000071*f₀ ≤ ((offers P.room.factor (Trees.classSet T.Y c) v).card : ℝ) :=
  T.draw.primary_lower (fun w ↦ (P.room.factor_bounds w).2) v c

def outerSet (c : Trees.Split) :=
  (Trees.part T.Y c).image (inclusion P.reserves.host.selected)

lemma outer_subset (c : Trees.Split) : T.outerSet c ⊆ P.reserves.host.selected \ {x,y} :=
  (image_mono (inclusion P.reserves.host.selected) (T.draw.part_subset c)).trans P.room.base_in

lemma outside (c : Trees.Split) (v : V) :
    ξ*f₀ ≤ ((offers P.reserves.host.factor (T.outerSet c) v).card : ℝ) := by
  unfold outerSet
  rw [← P.room.global_count _ _ (T.draw.part_subset c)]
  exact T.draw.secondary_lower (P.room.global_lower P.reserves.host.first) v c

lemma zone_disjoint (c : Trees.Split) : Disjoint T.zone (T.outerSet c) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨w,hw1,he⟩ := mem_image.mp hw
  obtain rfl := (inclusion P.reserves.host.selected).injective he
  rw [Trees.classSet,Trees.picks,singleton_biUnion] at hz
  have hn : (Sum.inl false : Trees.Pick) ≠ Trees.atom c := by
    rcases c with (_|⟨i,b⟩) <;> simp [Trees.atom]
  exact Finset.disjoint_left.mp (T.draw.separate hn) hz hw1

end Starts

end Prepared

theorem prepare_starts (ht : Tough G (10^52)) (ho : 10^52+1 ≤ Nat.card V) (x y : V) :
    ∃ P : Prepared G x y, Nonempty P.Starts := by
  obtain ⟨P⟩ := prepare ht ho x y
  exact ⟨P,P.starts⟩

end

end Chvatal.V49.Quant

end

/- Chvatal.V49.Trees.Branch -/
section

/-!
# Rooted subgraphs of the six layers

The parent decreases the layer index. Every vertex reached from a
root has a unique such root, including vertices in the interior.
-/

namespace Chvatal.V49.Quant.Trees.Layered

open Finset SimpleGraph Cells
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Fin 6 → Finset V}
    (T : Layered G U) {r s : ↥(U 0)} {x y z : V} {n : ℕ}

def level (r : ↥(U 0)) : ℕ → Finset V
  | 0 => {r.val}
  | n+1 => (level r n).biUnion T.kids

lemma single (h : z ∈ T.kids x) (h' : z ∈ T.kids y) : x = y := by
  by_contra hn
  exact disjoint_left.mp (T.unique hn) h h'

lemma inside (r : ↥(U 0)) (hn : n < 6) : T.level r n ⊆ U ⟨n,hn⟩ := by
  induction n with
  | zero => exact singleton_subset_iff.mpr r.property
  | succ n ih =>
    rw [level]
    exact biUnion_subset.mpr fun x hx ↦ T.next ⟨n,by omega⟩ x (ih (by omega) hx)

lemma same_root (h : x ∈ T.level r n) (h' : x ∈ T.level s n) : r = s := by
  induction n generalizing x with
  | zero =>
    simp only [level,mem_singleton] at h h'
    exact Subtype.ext (h.symm.trans h')
  | succ n ih =>
    rw [level] at h h'
    obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp h'
    have he := T.single hy' hz'
    exact ih hy (he.symm ▸ hz)

lemma level_step (r : ↥(U 0)) (hn : n < 5) :
    (T.level r (n+1)).card = (T.level r n).card * fan ⟨n,hn⟩ := by
  rw [level,card_biUnion (fun _ _ _ _ h ↦ T.unique h)]
  exact sum_const_nat fun x hx ↦ T.size ⟨n,hn⟩ x (T.inside r (by omega : n < 6) hx)

lemma sixteen (r : ↥(U 0)) : (T.level r 5).card = 16 := by
  rw [T.level_step r (show 4 < 5 by decide),T.level_step r (show 3 < 5 by decide),
    T.level_step r (show 2 < 5 by decide),T.level_step r (show 1 < 5 by decide),
    T.level_step r (show 0 < 5 by decide)]
  norm_num [fan,level]

def depth (U : Fin 6 → Finset V) (x : V) :=
  if h : ∃ j, x ∈ U j then h.choose.val else 0

include T in
lemma depth_eq {j : Fin 6} (hx : x ∈ U j) : depth U x = j.val := by
  have hh : ∃ i, x ∈ U i := ⟨j,hx⟩
  rw [depth,dite_eq_left hh]
  have he : hh.choose = j := by
    by_contra hn
    exact disjoint_left.mp (T.apart hn) hh.choose_spec hx
  rw [he]

lemma depth_level (hn : n < 6) (hx : x ∈ T.level r n) : depth U x = n :=
  T.depth_eq (T.inside r hn hx)

def forest : Forest V where
  depth := depth U
  parent x := if h : ∃ y, x ∈ T.kids y ∧ depth U y < depth U x then h.choose else x
  decreases x := by
    split
    · rename_i h
      exact fun _ ↦ h.choose_spec.2
    · exact fun h ↦ (h rfl).elim

lemma parent_eq (hn : n < 5) (hx : x ∈ T.level r n) (hy : y ∈ T.kids x) :
    T.forest.parent y = x := by
  have hh : ∃ z, y ∈ T.kids z ∧ depth U z < depth U y := by
    refine ⟨x,hy,?_⟩
    rw [T.depth_level (by omega) hx,T.depth_eq (T.next ⟨n,hn⟩ x
      (T.inside r (by omega : n < 6) hx) hy)]
    exact Nat.lt_succ_self _
  simp only [forest,dite_eq_left hh]
  exact T.single hh.choose_spec.1 hy

lemma parent_step (h : T.forest.parent x ≠ x) : x ∈ T.kids (T.forest.parent x) := by
  simp only [forest] at h ⊢
  split
  · rename_i hx
    exact hx.choose_spec.1
  · rename_i hx
    exact (h (by rw [dite_eq_right hx])).elim

def vertices (r : ↥(U 0)) := univ.biUnion fun i : Fin 6 ↦ T.level r i.val

lemma mem_vertices : x ∈ T.vertices r ↔ ∃ n < 6, x ∈ T.level r n := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨i.val,i.isLt,hi⟩
  · rintro ⟨n,hn,h⟩
    exact mem_biUnion.mpr ⟨⟨n,hn⟩,mem_univ _,h⟩

lemma rooted (r : ↥(U 0)) : T.forest.Rooted (T.vertices r) r.val := by
  refine ⟨T.mem_vertices.mpr ⟨0,by decide,by simp [level]⟩,?_⟩
  intro x hx hne
  obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hx
  cases n with
  | zero => exact (hne (mem_singleton.mp hh)).elim
  | succ n =>
    rw [level] at hh
    obtain ⟨y,hy,hs⟩ := mem_biUnion.mp hh
    rw [T.parent_eq (by omega) hy hs]
    exact ⟨T.mem_vertices.mpr ⟨n,by omega,hy⟩,(T.edge hs).ne⟩

def sub (r : ↥(U 0)) : G.Subgraph where
  verts := ↑(T.vertices r)
  Adj x y := x ∈ T.vertices r ∧ y ∈ T.vertices r ∧ x ≠ y ∧
    (T.forest.parent x = y ∨ T.forest.parent y = x)
  adj_sub := by
    rintro x y ⟨_,_,hn,he | he⟩
    · have h := T.edge (T.parent_step (fun h ↦ hn (h.symm.trans he)))
      rw [he] at h
      exact h.symm
    · have h := T.edge (T.parent_step (fun h ↦ hn (he.symm.trans h)))
      rwa [he] at h
  edge_vert := fun h ↦ h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩⟩

def tree (r : ↥(U 0)) : Access.Rooted G where
  tree := T.sub r
  isTree := by
    have he : (T.sub r).coe = T.forest.graph (T.vertices r) := by
      ext x y
      change (x.val ∈ T.vertices r ∧ y.val ∈ T.vertices r ∧ x.val ≠ y.val ∧ _) ↔ _
      simp only [Forest.graph,show x.val ∈ T.vertices r from x.property,
        show y.val ∈ T.vertices r from y.property,true_and,ne_eq,Subtype.ext_iff]
    rw [he]
    exact T.forest.isTree (T.rooted r)
  root := ⟨r.val,(T.rooted r).1⟩

lemma separate : Pairwise fun r s ↦ Disjoint (T.tree r).tree.verts (T.tree s).tree.verts := by
  intro r s hne
  refine Set.disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨n,hn,h⟩ := T.mem_vertices.mp hx
  obtain ⟨m,hm,h'⟩ := T.mem_vertices.mp hx'
  have he := (T.depth_level hn h).symm.trans (T.depth_level hm h')
  subst m
  exact hne (T.same_root h h')

lemma contained {B : Finset V} (h : ∀ i, U i ⊆ B) (r : ↥(U 0)) :
    (T.tree r).tree.verts ⊆ (↑B : Set V) := by
  intro x hx
  obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hx
  exact h _ (T.inside r hn hh)

end

end Chvatal.V49.Quant.Trees.Layered

end

/- Chvatal.V49.Trees.Nodes -/
section

/-!
# The seventeen ends of each node

The root has one child and the sixteen vertices in the sixth class
have none. All other reached vertices have two children. The block
map records the common root of exactly these seventeen ends.
-/

namespace Chvatal.V49.Quant.Trees.Layered

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Fin 6 → Finset V}
    (T : Layered G U) {r s : ↥(U 0)} {x y : V} {n : ℕ}

def node (r : ↥(U 0)) := insert r.val (T.level r 5)

lemma root_not_last (r : ↥(U 0)) : r.val ∉ T.level r 5 := by
  intro hx
  have he := (T.depth_eq r.property).symm.trans (T.depth_level (by decide) hx)
  exact (by decide : (0 : Fin 6).val ≠ 5) he

lemma seventeen (r : ↥(U 0)) : (T.node r).card = 17 := by
  rw [node,card_insert_of_notMem (T.root_not_last r),T.sixteen]

lemma node_vertices (r : ↥(U 0)) : T.node r ⊆ T.vertices r := by
  intro x hx
  rcases mem_insert.mp hx with he|hl
  · exact T.mem_vertices.mpr ⟨0,by decide,mem_singleton.mpr he⟩
  · exact T.mem_vertices.mpr ⟨5,by decide,hl⟩

lemma node_disjoint : Pairwise fun i j ↦ Disjoint (T.node i) (T.node j) := by
  intro i j hne
  exact disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (T.separate hne)
    (T.node_vertices i hi) (T.node_vertices j hj)

lemma neighbors (r : ↥(U 0)) (x : V) :
    (T.tree r).tree.neighborSet x ⊆ insert (T.forest.parent x) (↑(T.kids x) : Set V) := by
  rintro y ⟨_,_,hn,he|he⟩
  · exact .inl he.symm
  · have h := T.parent_step (fun h ↦ hn (he.symm.trans h))
    rw [he] at h
    exact .inr h

lemma root_neighbors (r : ↥(U 0)) :
    (T.tree r).tree.neighborSet r.val ⊆ (↑(T.kids r.val) : Set V) := by
  intro y hy
  rcases T.neighbors r _ hy with he|hk
  · have hn : r.val ≠ y := ((T.tree r).tree.adj_sub hy).ne
    have hl := T.forest.decreases r.val (fun h ↦ hn (h.symm.trans he.symm))
    change depth U _ < depth U r.val at hl
    rw [T.depth_eq r.property] at hl
    exact (Nat.not_lt_zero _ hl).elim
  · exact hk

lemma child_neighbors (hn : n < 5) (hx : x ∈ T.level r n) :
    (↑(T.kids x) : Set V) ⊆ (T.tree r).tree.neighborSet x := by
  intro y hy
  refine ⟨T.mem_vertices.mpr ⟨n,by omega,hx⟩,T.mem_vertices.mpr ⟨n+1,by omega,?_⟩,
    (T.edge hy).ne,.inr (T.parent_eq hn hx hy)⟩
  rw [level]
  exact mem_biUnion.mpr ⟨x,hx,hy⟩

variable [Finite V]

lemma subcubic (r : ↥(U 0)) : Access.Subcubic (T.tree r).tree := by
  intro x
  by_cases hx : x ∈ T.vertices r
  · have h := (Set.ncard_le_ncard (T.neighbors r x)).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_coe_finset] at h
    apply h.trans
    obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hx
    by_cases h5 : n = 5
    · subst n
      rw [T.last x (T.inside r hn hh),card_empty]
      decide
    rw [T.size ⟨n,by omega⟩ x (T.inside r hn hh)]
    unfold fan
    split <;> decide
  · have he : (T.tree r).tree.neighborSet x = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ hx ((T.tree r).tree.edge_vert h)
    rw [he,Set.ncard_empty]
    decide

lemma leaves (r : ↥(U 0)) : (T.tree r).leaves = (↑(T.node r) : Set V) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hx
    by_cases h0 : n = 0
    · subst n
      exact mem_insert.mpr (.inl (mem_singleton.mp hh))
    by_cases h5 : n = 5
    · subst n
      exact mem_insert.mpr (.inr hh)
    have hle := (Set.ncard_le_ncard (T.child_neighbors (by omega) hh)).trans h
    rw [Set.ncard_coe_finset,T.size ⟨n,by omega⟩ x (T.inside r hn hh)] at hle
    have hne : (⟨n,by omega⟩ : Fin 5) ≠ 0 := fun he ↦ h0 (congrArg Fin.val he)
    simp [fan,hne] at hle
  · intro hx
    refine ⟨T.node_vertices r hx,?_⟩
    rcases mem_insert.mp hx with rfl|hl
    · apply (Set.ncard_le_ncard (T.root_neighbors r)).trans
      rw [Set.ncard_coe_finset,T.size 0 r.val r.property]
      decide
    · have h := (Set.ncard_le_ncard (T.neighbors r x)).trans (Set.ncard_insert_le _ _)
      rw [Set.ncard_coe_finset,T.last x (T.inside r (by decide : 5 < 6) hl),card_empty] at h
      exact h

omit [Finite V] in
lemma leaf_count (r : ↥(U 0)) [Finite V] : (T.tree r).leaves.ncard = 17 := by
  rw [T.leaves,Set.ncard_coe_finset,T.seventeen]

def start := univ.biUnion T.node

def block (x : V) := if h : ∃ r, x ∈ T.node r then h.choose.val else x

omit [Finite V] in
lemma block_eq (hx : x ∈ T.node r) : T.block x = r.val := by
  have hh : ∃ s, x ∈ T.node s := ⟨r,hx⟩
  rw [block,dite_eq_left hh]
  have he : hh.choose = r := by
    by_contra hn
    exact disjoint_left.mp (T.node_disjoint hn) hh.choose_spec hx
  rw [he]

omit [Finite V] in
lemma mem_start : x ∈ T.start ↔ ∃ r, x ∈ T.node r := by simp [start]

omit [Finite V] in
lemma roots_start : U 0 ⊆ T.start := by
  intro x hx
  exact T.mem_start.mpr ⟨⟨x,hx⟩,mem_insert_self _ _⟩

omit [Finite V] in
lemma start_subset : T.start ⊆ U 0 ∪ U 5 := by
  intro x hx
  obtain ⟨r,hr⟩ := T.mem_start.mp hx
  rcases mem_insert.mp hr with rfl|hl
  · exact mem_union_left _ r.property
  · exact mem_union_right _ (T.inside r (by decide : 5 < 6) hl)

omit [Finite V] in
lemma fiber (r : ↥(U 0)) : T.start.filter (fun x ↦ T.block x = r.val) = T.node r := by
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨s,hs⟩ := T.mem_start.mp hx
    have h : s = r := Subtype.ext ((T.block_eq hs).symm.trans he)
    exact h ▸ hs
  · exact fun h ↦ ⟨T.mem_start.mpr ⟨r,h⟩,T.block_eq h⟩

omit [Finite V] in
theorem large : Large T.start 17 T.block := by
  intro x hx
  obtain ⟨r,hr⟩ := T.mem_start.mp hx
  rw [T.block_eq hr,T.fiber,T.seventeen]

end

end Chvatal.V49.Quant.Trees.Layered

end

/- Chvatal.V49.Trees.BranchDistance -/
section

/-!
# Depth as graph distance

Every edge changes the layer index by one. The parent walk realizes
the resulting lower bound on distance to the root.
-/

namespace Chvatal.V49.Quant.Trees.Layered

open Finset SimpleGraph Cells
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Fin 6 → Finset V}
    (T : Layered G U) {r : ↥(U 0)} {x y : V}

lemma depth_child (hx : x ∈ T.vertices r) (hy : y ∈ T.kids x) :
    depth U y = depth U x + 1 := by
  obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hx
  have hn' : n < 5 := by
    by_contra he
    have hn5 : n = 5 := by omega
    subst n
    rw [T.last x (T.inside r hn hh)] at hy
    exact notMem_empty _ hy
  rw [T.depth_level hn hh]
  exact T.depth_eq (T.next ⟨n,hn'⟩ x (T.inside r hn hh) hy)

lemma depth_edge {u v : ↥(T.vertices r)}
    (h : (T.forest.graph (T.vertices r)).Adj u v) : depth U u.val ≤ depth U v.val + 1 := by
  rcases h with ⟨hn,h|h⟩
  · have hs := T.parent_step (fun he ↦ hn (Subtype.ext (he.symm.trans h)))
    rw [h] at hs
    exact (T.depth_child v.property hs).le
  · have hs := T.parent_step (fun he ↦ hn (Subtype.ext (h.symm.trans he)))
    rw [h] at hs
    rw [T.depth_child u.property hs]
    omega

lemma depth_walk {u v : ↥(T.vertices r)} (p : (T.forest.graph (T.vertices r)).Walk u v) :
    depth U u.val ≤ depth U v.val + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have := T.depth_edge h
    rw [Walk.length_cons]
    omega

lemma distance (r : ↥(U 0)) (v : (T.tree r).tree.verts) :
    (T.tree r).tree.coe.dist v (T.tree r).root = depth U v.val := by
  have he : (T.sub r).coe = T.forest.graph (T.vertices r) := by
    ext x y
    change (x.val ∈ T.vertices r ∧ y.val ∈ T.vertices r ∧ x.val ≠ y.val ∧ _) ↔ _
    simp only [Forest.graph,show x.val ∈ T.vertices r from x.property,
      show y.val ∈ T.vertices r from y.property,true_and,ne_eq,Subtype.ext_iff]
  change (T.sub r).coe.dist v (T.tree r).root = _
  rw [he]
  refine le_antisymm (T.forest.distance (T.rooted r) v) ?_
  obtain ⟨p,hp⟩ := (T.forest.connected (T.rooted r)).exists_walk_length_eq_dist v
    ⟨r.val,(T.rooted r).1⟩
  have hl := T.depth_walk p
  rw [hp] at hl
  change depth U v.val ≤ depth U r.val + _ at hl
  rw [T.depth_eq r.property,show (0 : Fin 6).val = 0 from rfl,zero_add] at hl
  exact hl

lemma depth_five (r : ↥(U 0)) :
    (∀ v, (T.tree r).tree.coe.dist v (T.tree r).root ≤ 5) ∧
    ∃ v, (T.tree r).tree.coe.dist v (T.tree r).root = 5 := by
  constructor
  · intro v
    obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp v.property
    rw [T.distance,T.depth_level hn hh]
    omega
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T.level r 5).card by rw [T.sixteen]; decide)
    refine ⟨⟨x,T.mem_vertices.mpr ⟨5,by decide,hx⟩⟩,?_⟩
    rw [T.distance]
    exact T.depth_level (by decide) hx

end

end Chvatal.V49.Quant.Trees.Layered

end

/- Chvatal.V49.Trees.NodesFamily -/
section

/-!
# The sixteen starting sets inside the host

The regions contain every vertex of their respective trees. The
smaller starting sets contain exactly the ends for the first fifteen
families, and the entire parity class for the last partition.
-/

namespace Chvatal.V49.Quant.Prepared.Starts

open Finset SimpleGraph ShortTrees _root_.Chvatal.V49.Quant.Trees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.Starts)

def label : Option (Fin 15) → Fin 6 → Original
  | none, _ => .inl true
  | some i, r => .inr (i,r)

def region (i : Option (Fin 15)) := univ.biUnion fun r ↦ classSet T.Y (label i r)

def partition : Option (Fin 15) → Finset P.carrier
  | none => classSet T.Y (.inl true)
  | some i => (T.family i).start

lemma region_in (i : Option (Fin 15)) (r : Fin 6) :
    classSet T.Y (label i r) ⊆ T.region i :=
  fun _ h ↦ mem_biUnion.mpr ⟨r,mem_univ _,h⟩

lemma region_subset (i : Option (Fin 15)) : T.region i ⊆ P.room.base :=
  biUnion_subset.mpr fun _ _ ↦ T.draw.subset _

lemma region_disjoint : Pairwise fun i j ↦ Disjoint (T.region i) (T.region j) := by
  intro i j hne
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hz
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp hz'
  have hn : label i r ≠ label j s := by
    cases i <;> cases j <;> simp_all [label]
  exact disjoint_left.mp (T.draw.disjoint hn) hr hs

lemma region_zone (i : Option (Fin 15)) :
    Disjoint (T.region i) (classSet T.Y (.inl false)) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hz
  have hn : label i r ≠ .inl false := by cases i <;> simp [label]
  exact disjoint_left.mp (T.draw.disjoint hn) hr hz'

lemma tree_in (i : Fin 15) (r : ↥(layers T.Y i 0)) :
    ((T.family i).tree r).tree.verts ⊆ (↑(T.region (some i)) : Set P.carrier) :=
  (T.family i).contained (T.region_in (some i)) r

lemma partition_region (i : Option (Fin 15)) : T.partition i ⊆ T.region i := by
  cases i with
  | none => exact T.region_in none 0
  | some i =>
    exact (T.family i).start_subset.trans
      (union_subset (T.region_in (some i) 0) (T.region_in (some i) 5))

lemma partition_disjoint : Pairwise fun i j ↦ Disjoint (T.partition i) (T.partition j) :=
  fun i j h ↦ (T.region_disjoint h).mono (T.partition_region i) (T.partition_region j)

lemma partition_link (i : Option (Fin 15)) : Disjoint (T.partition i) P.room.link :=
  P.room.base_link.mono_left ((T.partition_region i).trans (T.region_subset i))

def block (parityBlock : P.carrier → P.carrier) :
    Option (Fin 15) → P.carrier → P.carrier
  | none => parityBlock
  | some i => (T.family i).block

def nodeMin : Option (Fin 15) → ℕ
  | none => 1400
  | some _ => 17

lemma partition_large {b : P.carrier → P.carrier} (hb : Large (T.partition none) 1400 b)
    (i : Option (Fin 15)) : Large (T.partition i) (nodeMin i) (T.block b i) := by
  cases i with
  | none => exact hb
  | some i => exact (T.family i).large

lemma partition_lower (i : Option (Fin 15)) (v : P.carrier) :
    0.000071*f₀ ≤ ((offers P.room.factor (T.partition i) v).card : ℝ) := by
  have h : classSet T.Y (label i 0) ⊆ T.partition i := by
    cases i with
    | none => exact Subset.refl _
    | some i => exact (T.family i).roots_start
  exact (T.inner (label i 0) v).trans (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ h)))

def alpha : Option (Fin 15) → ℝ
  | none => 0.111
  | some _ => 1.08*0.82*(a 0 + a 5)

lemma alpha_sum : (∑ i : Fin 15, alpha (some i)) < 0.248 := by
  norm_num [alpha,a,nsmul_eq_mul]

lemma price_sum :
    4*((16 + 0.382/0.000071)/49999 + 1/17 +
      (1/0.18)*((∑ i : Fin 15, alpha (some i))/17 + alpha none/1400)) < 1 := by
  norm_num [alpha,a,nsmul_eq_mul]

lemma separate_cost :
    4*((16 + 0.382/0.000071)/49999 + 1/17 +
      (1/0.18)*(∑ i, alpha i / nodeMin i)) < 1 := by
  rw [Fintype.sum_option]
  norm_num [alpha,a,nodeMin,nsmul_eq_mul]

lemma partition_upper (i : Option (Fin 15)) (v : P.carrier) :
    ((offers P.room.factor (T.partition i) v).card : ℝ) ≤ alpha i * f₀ := by
  have hh (c : Original) := (T.draw.bounds (fun w ↦ (P.room.factor_bounds w).2) v c).2
  cases i with
  | none =>
    apply le_trans (hh (.inl true))
    norm_num [price,alpha,f₀]
  | some i =>
    have h : offers P.room.factor (T.partition (some i)) v ⊆
        offers P.room.factor (layers T.Y i 0) v ∪ offers P.room.factor (layers T.Y i 5) v := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      rcases mem_union.mp ((T.family i).start_subset hz) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,he⟩)
    apply le_trans (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _)))
    rw [Nat.cast_add]
    apply le_trans (add_le_add (hh (.inr (i,0))) (hh (.inr (i,5))))
    simp only [price,alpha]
    exact le_of_eq (by ring)

end

end Chvatal.V49.Quant.Prepared.Starts

end

/- Chvatal.V49.Trees.Join -/
section

/-!
# Joining the sixteen partitions in the host

The parity partition uses the given labels. The other fifteen use the
root of each small tree as a label. All routes are chosen in the same
conflict system, so their vertices are distinct across partitions too.
-/

namespace Chvatal.V49.Quant.Prepared.Starts

open Finset ShortTrees
open Chvatal.Join (Short ToughOn)
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.Starts)

lemma partition_nonempty (i : Option (Fin 15)) : (T.partition i).Nonempty := by
  let v : P.carrier := ⟨x,P.reserves.host.left_mem⟩
  have hh := lt_of_lt_of_le (by norm_num [f₀] : (0 : ℝ) < 0.000071*f₀)
    (T.partition_lower i v)
  exact (card_pos.mp (Nat.cast_pos.mp hh)).mono (filter_subset _ _)

def diagram (b : P.carrier → P.carrier) : Diagram P.carrier (Option (Fin 15)) where
  G := P.localGraph
  P := T.partition
  L := fun _ ↦ P.room.link
  b := T.block b
  nonempty := T.partition_nonempty
  apart := fun _ j ↦ (T.partition_link j).symm.mono_left sdiff_subset
  lists := ∅
  allowed := fun _ _ q ↦ q = fun _ ↦ ∅
  outside := by
    rintro _ _ _ _ rfl _
    simp [Finset.disjoint_left]

lemma diagram_ready {b : P.carrier → P.carrier} (hb : Large (T.partition none) 1400 b) :
    (T.diagram b).Ready := by
  have ht : ToughOn P.localGraph P.room.link 49999 := by
    intro S hS
    exact_mod_cast P.room.tough S hS
  have hL (v : P.carrier) :
      0.18*f₀ ≤ ((offers P.room.factor P.room.link v).card : ℝ) ∧
        ((offers P.room.factor P.room.link v).card : ℝ) ≤ 0.382*f₀ := by
    have hl := (Nat.cast_le (α := ℝ)).mpr (P.room.factor_bounds v).1.1
    have hu := (Nat.cast_le (α := ℝ)).mpr (P.room.factor_bounds v).1.2
    push_cast at hl hu
    constructor <;> linarith only [hl,hu]
  refine (T.diagram b).disjoint_ready (L := P.room.link) (a := alpha) (size := nodeMin)
    (m₀ := 17) (μ := 0.000071) (lam := 0.18) (β := 0.382)
    (fun _ ↦ rfl) T.partition_disjoint T.partition_link (fun _ _ _ ↦ Iff.rfl) rfl
    P.room.sub (by norm_num) ht (by decide) ?_ (T.partition_large hb)
    (by norm_num [f₀]) (by norm_num) (by norm_num) (by norm_num) ?_
    (fun i v _ ↦ T.partition_lower i v) (fun i v _ ↦ T.partition_upper i v)
    (fun _ v _ ↦ (hL v).1) (fun _ v _ ↦ (hL v).2) ?_
  · intro i
    cases i <;> norm_num [nodeMin]
  · intro i
    cases i <;> norm_num [alpha,_root_.Chvatal.V49.Quant.Trees.a]
  · simpa only [Fintype.card_option,Fintype.card_fin,show (15 : ℕ) + 1 = 16 from rfl,
      Nat.cast_ofNat] using separate_cost.le

theorem join {b : P.carrier → P.carrier} (hb : Large (T.partition none) 1400 b) :
    ∃ K : Option (Fin 15) → Finset (Route P.carrier),
      (∀ i, Links P.localGraph (T.partition i) (T.block b i) (K i)) ∧
      (∀ i, ∀ p ∈ K i, Short P.localGraph (T.partition i) P.room.link p) ∧
      (∀ {i j p q}, p ∈ K i → q ∈ K j → (i,p) ≠ (j,q) → Disjoint p.used q.used) := by
  have hr := T.diagram_ready hb
  obtain ⟨R,hR,hfree⟩ := hr.select
  exact ⟨(T.diagram b).routes R,(T.diagram b).routes_links hr hR,
    fun _ _ hp ↦ (T.diagram b).routes_short hp,
    fun {_ _ _ _} hp hq hne ↦ (T.diagram b).routes_apart hfree hp hq hne⟩

end

end Chvatal.V49.Quant.Prepared.Starts

end

/- Chvatal.V49.Trees.RestoreForest -/
section

/-!
# Restoring the vertices of each branching tree

Only visited vertices belong to the support. A vertex in the support
has all its forest neighbors in one tree. The seventeen ends of that
tree have degree one, so each can receive a joining edge.
-/

namespace Chvatal.V49.Quant.Trees.Layered

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {U : Fin 6 → Finset W}
    (T : Layered G U) {r : ↥(U 0)} {x y : W}

def support := univ.biUnion T.vertices

lemma mem_support : x ∈ T.support ↔ ∃ r, x ∈ T.vertices r := by
  simp [support]

lemma support_subset : T.support ⊆ univ.biUnion U := by
  intro x hx
  obtain ⟨r,hr⟩ := T.mem_support.mp hx
  obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hr
  exact mem_biUnion.mpr ⟨⟨n,hn⟩,mem_univ _,T.inside r hn hh⟩

lemma start_support : T.start ⊆ T.support := by
  intro x hx
  obtain ⟨r,hr⟩ := T.mem_start.mp hx
  exact T.mem_support.mpr ⟨r,T.node_vertices r hr⟩

def branch (x y : W) := ∃ r, (T.tree r).tree.Adj x y

lemma branch_edge (h : T.branch x y) : G.Adj x y := by
  obtain ⟨r,hr⟩ := h
  exact (T.tree r).tree.adj_sub hr

lemma branch_symm (h : T.branch x y) : T.branch y x := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(T.tree r).tree.adj_symm hr⟩

lemma branch_mem (h : T.branch x y) : x ∈ T.support := by
  obtain ⟨r,hr⟩ := h
  exact T.mem_support.mpr ⟨r,(T.tree r).tree.edge_vert hr⟩

lemma branch_neighbors (hx : x ∈ T.vertices r) :
    {y | T.branch x y} = (T.tree r).tree.neighborSet x := by
  ext y
  constructor
  · rintro ⟨s,hs⟩
    have he : r = s := by
      by_contra hn
      exact Set.disjoint_left.mp (T.separate hn) hx ((T.tree s).tree.edge_vert hs)
    subst s
    exact hs
  · exact fun h ↦ ⟨r,h⟩

lemma branch_outside (hx : x ∉ T.support) : {y | T.branch x y}.ncard = 0 := by
  have he : {y | T.branch x y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ hx (T.branch_mem h)
  rw [he,Set.ncard_empty]

lemma branch_bound [Finite W] (hx : x ∈ T.support) : {y | T.branch x y}.ncard ≤ 3 := by
  obtain ⟨r,hr⟩ := T.mem_support.mp hx
  rw [T.branch_neighbors hr]
  exact T.subcubic r x

lemma branch_low [Finite W] (hx : x ∈ T.start) : {y | T.branch x y}.ncard ≤ 1 := by
  obtain ⟨r,hr⟩ := T.mem_start.mp hx
  rw [T.branch_neighbors (T.node_vertices r hr)]
  have he : x ∈ (T.tree r).leaves := by rw [T.leaves]; exact hr
  exact he.2

lemma branch_constant (c : W → Bool) (hc : ∀ a b, T.branch a b → c a = c b)
    (hx : x ∈ T.vertices r) : c x = c r.val := by
  obtain ⟨n,hn,hh⟩ := T.mem_vertices.mp hx
  clear hx
  induction n generalizing x with
  | zero => exact congrArg c (mem_singleton.mp hh)
  | succ n ih =>
    rw [level] at hh
    obtain ⟨y,hy,hs⟩ := mem_biUnion.mp hh
    exact (hc y x ⟨r,T.child_neighbors (by omega) hy hs⟩).symm.trans (ih (by omega) hy)

lemma block_constant (c : W → Bool) (hc : ∀ a b, T.branch a b → c a = c b)
    (hx : x ∈ T.start) : c x = c (T.block x) := by
  obtain ⟨r,hr⟩ := T.mem_start.mp hx
  rw [T.block_eq hr]
  exact T.branch_constant c hc (T.node_vertices r hr)

end

end Chvatal.V49.Quant.Trees.Layered

end

/- Chvatal.V49.Trees.Restore -/
section

/-!
# Connecting the branching trees along their ends

First lift all the selected edges to the ambient graph. A Boolean
label constant on these edges is constant on every original tree
and hence on every node. The linking condition then gives connectivity.
A spanning tree preserves the support and all upper degree bounds.
-/

namespace Chvatal.V49.Quant.Trees.Layered

open Finset SimpleGraph ShortTrees Modules
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [DecidableEq W] {G : SimpleGraph V} {e : W ↪ V}
    {U : Fin 6 → Finset W} {L : Finset W} {K : Finset (Route W)}
    (T : Layered (G.comap e) U) (H : Routes (G.comap e) T.start L K)

def assembly : G.Subgraph where
  verts := e '' (↑(T.support ∪ K.biUnion Route.used) : Set W)
  Adj x y := ∃ a b, e a = x ∧ e b = y ∧
    (T.branch a b ∨ H.arcs.step a b ∨ H.arcs.step b a)
  adj_sub := by
    rintro x y ⟨a,b,rfl,rfl,h|h|h⟩
    · exact T.branch_edge h
    · exact H.arcs.edge h
    · exact (H.arcs.edge h).symm
  edge_vert := by
    rintro x y ⟨a,b,rfl,rfl,h|h|h⟩
    · exact ⟨a,mem_union_left _ (T.branch_mem h),rfl⟩
    · exact ⟨a,mem_union_right _ (H.arcs.support h).1,rfl⟩
    · exact ⟨a,mem_union_right _ (H.arcs.support h).2,rfl⟩
  symm := ⟨by
    rintro x y ⟨a,b,rfl,rfl,h⟩
    exact ⟨b,a,rfl,rfl,h.imp (T.branch_symm) Or.symm⟩⟩

lemma assembly_degree [Finite W] (x : W) :
    ((T.assembly H).neighborSet (e x)).ncard ≤
      {y | T.branch x y}.ncard + (H.arcs.nbrs x).ncard := by
  have hs : (T.assembly H).neighborSet (e x) ⊆ e '' ({y | T.branch x y} ∪ H.arcs.nbrs x) := by
    rintro _ ⟨a,b,he,rfl,h⟩
    have := e.injective he
    subst a
    exact ⟨b,h,rfl⟩
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans (Set.ncard_union_le _ _))

lemma assembly_constant (hl : Links (G.comap e) T.start T.block K) (c : W → Bool)
    (hc : ∀ a b, T.branch a b → c a = c b) (hd : ∀ a b, H.arcs.step a b → c a = c b) :
    ∀ x ∈ T.support ∪ K.biUnion Route.used, ∀ y ∈ T.support ∪ K.biUnion Route.used, c x = c y := by
  have hh : ∀ x ∈ T.start, ∀ y ∈ T.start, c x = c y := by
    refine hl.joins c ?_ ?_
    · intro x hx y hy he
      rw [T.block_constant c hc hx,T.block_constant c hc hy,he]
    · intro p hp
      exact (H.constant c hd p hp p.stop (mem_insert_of_mem (mem_insert_self _ _))).symm
  have hw (x : W) (hx : x ∈ T.support ∪ K.biUnion Route.used) :
      ∃ y ∈ T.start, c x = c y := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨r,hr⟩ := T.mem_support.mp hx
      exact ⟨r.val,T.roots_start r.property,T.branch_constant c hc hr⟩
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact ⟨p.start,(H.short _ hp).1,H.constant c hd p hp x hx⟩
  intro x hx y hy
  obtain ⟨v,hv,hx'⟩ := hw _ hx
  obtain ⟨w,hw,hy'⟩ := hw _ hy
  exact hx'.trans ((hh v hv w hw).trans hy'.symm)

lemma assembly_connected (hl : Links (G.comap e) T.start T.block K) (hne : T.start.Nonempty) :
    (T.assembly H).coe.Connected := by
  let S := T.assembly H
  obtain ⟨x,hx⟩ := hne
  let v : ↥S.verts := ⟨e x,x,mem_union_left _ (T.start_support hx),rfl⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v,?_⟩
  let P (a : W) := ∃ ha : e a ∈ S.verts, S.coe.Reachable v ⟨e a,ha⟩
  let c (a : W) := decide (P a)
  have he (a b) (h : S.Adj (e a) (e b)) : c a = c b := by
    have hi : P a ↔ P b := by
      constructor
      · rintro ⟨ha,hv⟩
        exact ⟨S.edge_vert (S.adj_symm h),hv.trans (Adj.reachable h)⟩
      · rintro ⟨hb,hv⟩
        exact ⟨S.edge_vert h,hv.trans (Adj.reachable (S.adj_symm h))⟩
    simp [c,hi]
  have h₁ : ∀ a b, T.branch a b → c a = c b :=
    fun a b h ↦ he _ _ ⟨a,b,rfl,rfl,.inl h⟩
  have h₂ : ∀ a b, H.arcs.step a b → c a = c b :=
    fun a b h ↦ he _ _ ⟨a,b,rfl,rfl,.inr (.inl h)⟩
  rintro ⟨_,⟨y,hy,rfl⟩⟩
  have hi : c y = true :=
    (T.assembly_constant H hl c h₁ h₂ y hy x (mem_union_left _ (T.start_support hx))).trans
      (decide_eq_true (show P x from ⟨v.property, Reachable.rfl⟩))
  exact (of_decide_eq_true hi : P y).choose_spec

include H in
lemma no_internal_route (hd : Disjoint L T.support) {x : W}
    (hx : x ∈ T.support) (hn : x ∉ T.start) : x ∉ K.biUnion Route.used := by
  intro h
  obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp h
  have hh := H.short _ hp
  rcases mem_insert.mp hx' with rfl|hx'
  · exact hn hh.1
  rcases mem_insert.mp hx' with rfl|hx'
  · exact hn hh.2.1
  exact disjoint_left.mp hd (mem_sdiff.mp (hh.inside.1 hx')).1 hx

variable [Finite W] [Finite V]

include H in
theorem restore_ends (hl : Links (G.comap e) T.start T.block K) (hne : T.start.Nonempty)
    (hd : Disjoint L T.support) :
    ∃ S : G.Subgraph, S.verts = e '' (↑(T.support ∪ K.biUnion Route.used) : Set W) ∧
      S.coe.IsTree ∧ Access.Subcubic S ∧ ∀ x ∈ T.start, (S.neighborSet (e x)).ncard ≤ 2 := by
  obtain ⟨S,hs,hsub,ht⟩ := prune (T.assembly_connected H hl hne)
  have hc (x : W) : (S.neighborSet (e x)).ncard ≤
      {y | T.branch x y}.ncard + (H.arcs.nbrs x).ncard := by
    refine (Set.ncard_le_ncard ?_).trans (T.assembly_degree H x)
    exact fun _ hy ↦ hsub.2 hy
  have low (x : W) (hx : x ∈ T.start) : (S.neighborSet (e x)).ncard ≤ 2 :=
    (hc x).trans (Nat.add_le_add (T.branch_low hx) (H.low hx))
  refine ⟨S,hs,ht,?_,low⟩
  intro v
  by_cases hv : v ∈ S.verts
  · rw [hs] at hv
    obtain ⟨x,_,rfl⟩ := hv
    by_cases hn : x ∈ T.start
    · exact (low x hn).trans (by decide)
    refine (hc x).trans ?_
    by_cases hx : x ∈ T.support
    · rw [H.arcs.outside x (T.no_internal_route H hd hx hn),Nat.add_zero]
      exact T.branch_bound hx
    · rw [T.branch_outside hx,Nat.zero_add]
      exact (H.arcs.bounded x).trans (by decide)
  · have he : S.neighborSet v = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hy ↦ hv (S.edge_vert hy)
    simp [he]

include H in
theorem restore (hl : Links (G.comap e) T.start T.block K) (hne : T.start.Nonempty)
    (hd : Disjoint L T.support) :
    ∃ S : G.Subgraph, S.verts = e '' (↑(T.support ∪ K.biUnion Route.used) : Set W) ∧
      S.coe.IsTree ∧ Access.Subcubic S ∧ ∀ x ∈ U 0, (S.neighborSet (e x)).ncard ≤ 2 := by
  obtain ⟨S,hs,ht,hc,hlow⟩ := T.restore_ends H hl hne hd
  exact ⟨S,hs,ht,hc,fun x hx ↦ hlow x (T.roots_start hx)⟩

end

end Chvatal.V49.Quant.Trees.Layered

end

/- Chvatal.V49.Trees.CombineLocal -/
section

/-!
# Children from disjoint modules

The first level contributes one core per module. Higher levels can have
several cores. The two kinds of modules reserve children in the same
colour class, while the vertices left over in a higher module use its
unmarked reserve.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules Join.Sample Incidence
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

def gather (D : Set (Set V)) (A : ∀ i : ↥D, Finset ↥i.val) : Finset V :=
  univ.biUnion fun i ↦ (A i).image Subtype.val

variable {D E : Set (Set V)} {A : ∀ i : ↥D, Finset ↥i.val} {B : ∀ i : ↥E, Finset ↥i.val}

lemma mem_gather {v : V} :
    v ∈ gather D A ↔ ∃ i : ↥D, ∃ z ∈ A i, z.val = v := by
  simp only [gather, mem_biUnion, mem_image, mem_univ, true_and]

lemma gather_five (hd : D.PairwiseDisjoint id) (T : ∀ i : ↥D, Finset ↥i.val)
    (h : ∀ i, Children (G.induce i.val) (A i) (T i) 5) :
    Children G (gather D A) (gather D T) 5 := by
  refine Children.many (B := fun i ↦ (A i).image Subtype.val)
    (P := fun i ↦ (T i).image Subtype.val) (fun i ↦ (h i).lift) ?_
  intro i j hn
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  obtain ⟨b,_,he⟩ := mem_image.mp hz'
  exact Set.disjoint_left.mp (hd i.property j.property (fun e ↦ hn (Subtype.ext e)))
    a.property (he ▸ b.property)

lemma separate {M : Set (Set V)} (hm : M.PairwiseDisjoint id)
    (hd : D ⊆ M) (he : E ⊆ M) (hne : Disjoint D E) :
    Disjoint (gather D A) (gather E B) := by
  refine disjoint_left.mpr ?_
  intro v hv hv'
  obtain ⟨i,a,_,rfl⟩ := mem_gather.mp hv
  obtain ⟨j,b,_,hb⟩ := mem_gather.mp hv'
  have hn : i.val ≠ j.val := fun e ↦ Set.disjoint_left.mp hne i.property (e.symm ▸ j.property)
  exact Set.disjoint_left.mp (hm (hd i.property) (he j.property) hn)
    a.property (hb ▸ b.property)

lemma gathered_pull (D : Set (Set V)) (U : Finset V) :
    gather D (fun i ↦ pull i.val U) ⊆ U := by
  intro v hv
  obtain ⟨_,_,hz,rfl⟩ := mem_gather.mp hv
  exact mem_part.mp hz

variable (P : Prepared G x y)

def coreVertices : Finset V :=
  gather (lo P.reserves) (fun i ↦ univ \ lowReserve P.reserves i) ∪
  gather (hi P.reserves) (fun i ↦ (⋃₀ (P.reserves.host.higher.inside i).cores).toFinset)

def noncores : Finset V := univ \ P.coreVertices

def reserveParents : Finset V :=
  gather (lo P.reserves) (lowReserve P.reserves) ∪
  gather (hi P.reserves) (highReserve P.reserves)

def innerLeft : Finset V :=
  gather (hi P.reserves) (fun i ↦ (P.reserves.host.higher.inside i).left)

def freeReserve : Finset V :=
  gather (hi P.reserves) (fun i ↦ highReserve P.reserves i \
    (P.reserves.host.higher.inside i).marks.image (inclusion (highReserve P.reserves i)))

lemma reserve_five : Children G P.reserveParents (P.classes .A₀'') 5 := by
  have ha := gather_five P.reserves.first.separate
    (fun i ↦ pull i.val (P.classes .A₀'')) P.low_children
  have hb := gather_five P.reserves.host.higher.separate
    (fun i ↦ pull i.val (P.classes .A₀'')) P.high_children
  refine (ha.union hb ?_).mono (by rfl) (union_subset (gathered_pull _ _) (gathered_pull _ _))
  exact separate P.reserves.host.packed.disjoint (fun _ h ↦ h.1)
    (fun _ h ↦ h.1) P.reserves.host.packed.split_levels.2

lemma left_five : Children G P.innerLeft P.freeReserve 5 :=
  gather_five P.reserves.host.higher.separate _
    (fun i ↦ (P.reserves.host.higher.inside i).children)

lemma parent_cover : P.noncores ⊆ (P.reserves.host.left ∪ P.reserves.host.selected) ∪
    (P.reserveParents ∪ P.innerLeft) := by
  intro v hv
  have hn := (mem_sdiff.mp hv).2
  by_cases hs : v ∈ P.reserves.host.selected
  · exact mem_union_left _ (mem_union_right _ hs)
  by_cases hm : v ∈ ⋃₀ P.reserves.host.modules
  case neg =>
    have hh : v ∈ (↑P.reserves.host.left : Set V) := by
      rw [P.reserves.host.remainder]
      exact ⟨hs,hm⟩
    exact mem_union_left _ (mem_union_left _ hh)
  apply mem_union_right
  obtain ⟨D,hD,hvD⟩ := hm
  rw [P.reserves.host.packed.split_levels.1] at hD
  rcases hD with hD|hD
  · let i : ↥(lo P.reserves) := ⟨D,hD⟩
    let a : ↥i.val := ⟨v,hvD⟩
    have hr : a ∈ lowReserve P.reserves i := by
      by_contra hab
      exact hn (mem_union_left _ (mem_gather.mpr ⟨i,a,mem_sdiff.mpr ⟨mem_univ _,hab⟩,rfl⟩))
    exact mem_union_left _ (mem_union_left _ (mem_gather.mpr ⟨i,a,hr,rfl⟩))
  · let i : ↥(hi P.reserves) := ⟨D,hD⟩
    let a : ↥i.val := ⟨v,hvD⟩
    by_cases hr : a ∈ highReserve P.reserves i
    · exact mem_union_left _ (mem_union_right _ (mem_gather.mpr ⟨i,a,hr,rfl⟩))
    have hl : a ∈ (↑(P.reserves.host.higher.inside i).left : Set ↥i.val) := by
      rw [(P.reserves.host.higher.inside i).remainder]
      refine ⟨hr,fun hu ↦ hn ?_⟩
      exact mem_union_right _ (mem_gather.mpr ⟨i,a,Set.mem_toFinset.mpr hu,rfl⟩)
    exact mem_union_right _ (mem_gather.mpr ⟨i,a,hl,rfl⟩)

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Trees.Combine -/
section

/-!
# Five children for every vertex outside the cores

All four choices of children have disjoint target sets. Keeping their
union explicit will allow a further assignment from the parity class
to the cores. No child in the present assignment belongs to the class
reserved for that further choice.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules Incidence
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) {Z : Finset V}

def childTargets (Z : Finset V) :=
  (Z ∪ P.classes .A₀) ∪ (P.classes .A₀'' ∪ P.freeReserve)

lemma class_host (c : Colour) : Disjoint (P.classes c) P.reserves.host.selected := by
  refine disjoint_left.mpr ?_
  intro v hv hh
  exact (mem_sdiff.mp (P.draw.subset c hv)).2 (mem_union_left _ hh)

lemma free_host : Disjoint P.freeReserve P.reserves.host.selected := by
  refine disjoint_left.mpr ?_
  intro v hv hh
  obtain ⟨i,z,_,rfl⟩ := mem_gather.mp hv
  exact (P.reserves.host.packed.good _ i.property.1).1 z.property hh

lemma class_free (c : Colour) : Disjoint (P.classes c) P.freeReserve := by
  refine disjoint_left.mpr ?_
  intro v hv hh
  obtain ⟨i,z,hz,rfl⟩ := mem_gather.mp hh
  exact (high_available P.reserves i z).mp (P.draw.subset c hv) (mem_sdiff.mp hz).1

lemma childTargets_host (Z : Finset V) :
    P.childTargets Z ∩ P.reserves.host.selected ⊆ Z := by
  intro v hv
  obtain ⟨hv,hh⟩ := mem_inter.mp hv
  rcases mem_union.mp hv with h|h
  · exact (mem_union.mp h).resolve_right (disjoint_right.mp (P.class_host _) hh)
  · exact (disjoint_right.mp (disjoint_union_left.mpr ⟨P.class_host _,P.free_host⟩) hh h).elim

lemma childTargets_apart (Z : Finset V) (hz : Z ⊆ P.reserves.host.selected) :
    Disjoint (P.childTargets Z) (P.classes .A₀') :=
  disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨(P.class_host _).symm.mono_left hz,
      P.draw.disjoint (by simp)⟩,disjoint_union_left.mpr
      ⟨P.draw.disjoint (by simp),(P.class_free _).symm⟩⟩

theorem five (hc : Children G P.reserves.host.left Z 5)
    (hz : Z ⊆ P.reserves.host.selected) :
    Children G P.noncores (P.childTargets Z) 5 := by
  have ha := hc.union P.host_children ((P.class_host _).symm.mono_left hz)
  have hb := P.reserve_five.union P.left_five (P.class_free _)
  refine (ha.union hb ?_).mono P.parent_cover (by rfl)
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨(P.class_host _).symm.mono_left hz,P.free_host.symm.mono_left hz⟩,
    disjoint_union_right.mpr ⟨P.draw.disjoint (by simp),P.class_free _⟩⟩

theorem five_off (hc : Children G P.reserves.host.left Z 5)
    (hz : Z ⊆ P.reserves.host.selected) (hx : x ∉ Z) (hy : y ∉ Z) :
    Children G P.noncores (univ \ {x,y}) 5 := by
  refine (P.five hc hz).mono (by rfl) ?_
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro he
  rw [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact hx (P.childTargets_host Z (mem_inter.mpr ⟨hv,P.reserves.host.left_mem⟩))
  · exact hy (P.childTargets_host Z (mem_inter.mpr ⟨hv,P.reserves.host.right_mem⟩))

theorem core_count (hc : Children G P.reserves.host.left Z 5)
    (hz : Z ⊆ P.reserves.host.selected) :
    4 * Fintype.card V ≤ 5 * P.coreVertices.card := by
  have hh := (P.five hc hz).card.trans (card_le_univ _)
  rw [noncores,card_sdiff_of_subset (subset_univ _),card_univ] at hh
  omega

theorem core_exists (hc : Children G P.reserves.host.left Z 5)
    (hz : Z ⊆ P.reserves.host.selected) : P.coreVertices.Nonempty := by
  let : Nonempty V := ⟨x⟩
  have := Fintype.card_pos (α := V)
  have := P.core_count hc hz
  exact card_pos.mp (by omega)

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Trees.Targets -/
section

/-!
# Where the preferred paths may start and end

The target set includes every possible extra child as well as the four
kinds of ordinary children. In the host it can meet only the class set
aside for ordinary children. This keeps both endpoints and all the
parity representatives free of incoming arcs.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

lemma core_module {v : V} (hv : v ∈ P.coreVertices) :
    ∃ i : ↥P.reserves.host.modules, v ∈ i.val := by
  rcases mem_union.mp hv with h|h
  · obtain ⟨i,z,_,rfl⟩ := mem_gather.mp h
    exact ⟨⟨i.val,i.property.1⟩,z.property⟩
  · obtain ⟨i,z,_,rfl⟩ := mem_gather.mp h
    exact ⟨⟨i.val,i.property.1⟩,z.property⟩

lemma selected_noncore : P.reserves.host.selected ⊆ P.noncores := by
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _,fun h ↦ ?_⟩
  obtain ⟨i,hi⟩ := P.core_module h
  exact (P.reserves.host.packed.good _ i.property).1 hi hv

def owner (v : V) : ↥P.reserves.host.modules :=
  if h : ∃ i : ↥P.reserves.host.modules, v ∈ i.val then h.choose
  else ⟨P.reserves.host.nonempty.choose,P.reserves.host.nonempty.choose_spec⟩

lemma owner_of {v : V} (i : ↥P.reserves.host.modules) (h : v ∈ i.val) : P.owner v = i := by
  have hh : ∃ j : ↥P.reserves.host.modules, v ∈ j.val := ⟨i,h⟩
  rw [owner,dite_eq_left hh]
  apply Subtype.ext
  by_contra hn
  exact Set.disjoint_left.mp (P.reserves.host.packed.disjoint
    hh.choose.property i.property hn) hh.choose_spec h

namespace Starts

variable {P} (T : P.Starts)

def targets := P.childTargets T.zone ∪ P.classes .A₀'

lemma five : Modules.Children G P.noncores (P.childTargets T.zone) 5 :=
  P.five T.children (T.zone_subset.trans sdiff_subset)

include T in
lemma cores : 4 * Fintype.card V ≤ 5 * P.coreVertices.card :=
  P.core_count T.children (T.zone_subset.trans sdiff_subset)

lemma host_only : T.targets ∩ P.reserves.host.selected ⊆ T.zone := by
  intro v hv
  obtain ⟨hv,hh⟩ := mem_inter.mp hv
  exact P.childTargets_host T.zone (mem_inter.mpr
    ⟨(mem_union.mp hv).resolve_right (disjoint_right.mp (P.class_host _) hh),hh⟩)

lemma endpoints : x ∉ T.targets ∧ y ∉ T.targets := by
  constructor
  · intro hx
    exact (mem_sdiff.mp (T.zone_subset (T.host_only (mem_inter.mpr
      ⟨hx,P.reserves.host.left_mem⟩)))).2 (mem_insert_self _ _)
  · intro hy
    exact (mem_sdiff.mp (T.zone_subset (T.host_only (mem_inter.mpr
      ⟨hy,P.reserves.host.right_mem⟩)))).2 (by simp)

lemma split_free (c : Trees.Split) : Disjoint T.targets (T.outerSet c) := by
  refine disjoint_left.mpr ?_
  intro v h ht
  exact Finset.disjoint_left.mp (T.zone_disjoint c)
    (T.host_only (mem_inter.mpr ⟨h,(mem_sdiff.mp (T.outer_subset c ht)).1⟩)) ht

end Starts

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Trees.Candidates -/
section

/-!
# Candidate children for the parity tree

At level one the available vertices of a module belong to its core,
so one row of the module factor suffices. At higher levels we use a
factor row inside one core. In both cases the row yields at least
0.0076 f distinct vertices in the representative colour.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules ShortTrees Join.Sample Incidence
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

def candidates (i : ↥P.reserves.host.modules) :=
  (P.coreVertices ∩ P.classes .A₀').filter (· ∈ i.val)

lemma candidates_disjoint :
    Pairwise fun i j ↦ Disjoint (P.candidates i) (P.candidates j) := by
  intro i j h
  refine disjoint_left.mpr ?_
  intro v hv hw
  exact Set.disjoint_left.mp (P.reserves.host.packed.disjoint i.property j.property
    (fun e ↦ h (Subtype.ext e))) (mem_filter.mp hv).2 (mem_filter.mp hw).2

lemma candidate_row (i : ↥P.reserves.host.modules) :
    ∃ S : Finset V, S ∩ P.classes .A₀' ⊆ P.candidates i ∧
      76*f ≤ 10000*(S ∩ P.classes .A₀').card := by
  have hm := (Set.ext_iff.mp P.reserves.host.packed.split_levels.1 i.val).mp i.property
  rcases hm with h|h
  · let d : ↥(lo P.reserves) := ⟨i.val,h⟩
    obtain ⟨v,hv⟩ := (P.reserves.host.packed.good _ i.property).2.1
    let S := (offers (P.reserves.first.factor d) univ ⟨v,hv⟩).image Subtype.val
    have hs : S ∈ lowFactor P.reserves := ⟨d,_,⟨⟨v,hv⟩,rfl⟩,rfl⟩
    have ht := P.draw.rows S .A₀' (P.plan.common (.inl hs) (by simp))
    refine ⟨S,?_,ht.representatives (low_many _ hs).2⟩
    intro w hw
    obtain ⟨hs,hc⟩ := mem_inter.mp hw
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    have hz := (low_available P.reserves d z).mp (P.draw.subset _ hc)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_union_left _
      (mem_gather.mpr ⟨d,z,mem_sdiff.mpr ⟨mem_univ _,hz⟩,rfl⟩),hc⟩,z.property⟩
  · let d : ↥(hi P.reserves) := ⟨i.val,h⟩
    let H := P.reserves.host.higher.inside d
    obtain ⟨U,hU⟩ := H.nonempty
    let j : ↥H.cores := ⟨U,hU⟩
    obtain ⟨v,hv⟩ := (H.packed.good U hU).2.1
    let T := offers (H.coreFactor j) univ ⟨v,hv⟩
    let S := (T.image Subtype.val).image Subtype.val
    have hs : S ∈ coreFactor P.reserves ∪ P.plan.expand :=
      .inl ⟨d,_,⟨j,T,⟨⟨v,hv⟩,rfl⟩,rfl⟩,rfl⟩
    have ht := P.draw.full (P.plan.full hs).1 (P.plan.higher hs (c := .A₀') (by simp))
    have he : S.card = f := by
      unfold S T
      rw [card_image_of_injective _ Subtype.val_injective,
        card_image_of_injective _ Subtype.val_injective,factor_card (H.coreRegular j)]
    refine ⟨S,?_,ht.representatives (by rw [he]; exact Nat.mul_le_mul_right _ (by decide))⟩
    intro w hw
    obtain ⟨hs,hc⟩ := mem_inter.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    have ha : a.val ∈ (⋃₀ H.cores).toFinset :=
      Set.mem_toFinset.mpr ⟨U,hU,a.property⟩
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_union_right _
      (mem_gather.mpr ⟨d,a.val,ha,rfl⟩),hc⟩,a.val.property⟩

lemma candidates_size (i : ↥P.reserves.host.modules) :
    1400 * 25000000 ≤ (P.candidates i).card := by
  obtain ⟨S,hs,h⟩ := P.candidate_row i
  apply le_trans _ (card_le_card hs)
  unfold f at h
  omega

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Trees.Labels -/
section

/-!
# Representatives of the parity classes

Each module contributes 1400 disjoint blocks of 25 million candidates.
The common factor gives distinct representatives in the starting set.
The extra child of a representative belongs to the intended core, so
following the preferred child already gives the correct label in one step.
-/

namespace Chvatal.V49.Quant.Prepared.Starts

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.Starts)

abbrev indices (P : Prepared G x y) := ↥P.reserves.host.modules × Fin 1400

theorem representatives :
    ∃ (rep : indices P ↪ ↥(T.outerSet none)) (z : indices P ↪ V),
      ∀ i, G.Adj (rep i).val (z i) ∧ z i ∈ P.candidates i.1 := by
  obtain ⟨e,he⟩ := split_candidates P.candidates_disjoint P.candidates_size
  obtain ⟨g,w,hw⟩ := choose_reps (by decide : 0 < f₀) (by norm_num [ξ] : 0 < ξ)
    (by norm_num [ξ] : 1 ≤ ((25000000 : ℕ) : ℝ)*ξ) P.reserves.host.degree (T.outside none) e
  let z : indices P ↪ V :=
    ⟨fun i ↦ e (i,w i),fun _ _ h ↦ (Prod.mk.inj (e.injective h)).1⟩
  exact ⟨g,z,fun i ↦ ⟨P.reserves.host.sub (hw i),he _ _ _⟩⟩

abbrev Routes := ShortTrees.Children G T.targets P.noncores 4

def destination (C : T.Routes) (v : P.carrier) := P.owner (C.root 0 v.val)

def paritySet := Trees.part T.Y none

theorem labels :
    ∃ C : T.Routes, Nonempty (Labels T.paritySet 1400 (T.destination C)) := by
  obtain ⟨g,z,hz⟩ := T.representatives
  let e : indices P ↪ V := g.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hh (i : indices P) :
      z i ∈ P.classes .A₀' ∧ z i ∉ P.noncores ∧ G.Adj (e i) (z i) := by
    have hc := mem_inter.mp (mem_filter.mp (hz i).2).1
    exact ⟨hc.2,fun h ↦ (mem_sdiff.mp h).2 hc.1,(hz i).1⟩
  obtain ⟨C,hC⟩ := preferred T.five e z hh
    (P.childTargets_apart T.zone (T.zone_subset.trans sdiff_subset))
  have hr (i : indices P) : ∃ v ∈ T.paritySet, v.val = e i := mem_image.mp (g i).property
  choose L hL he using hr
  have hi : Function.Injective L := by
    intro i j h
    exact e.injective ((he i).symm.trans ((congrArg Subtype.val h).trans (he j)))
  refine ⟨C,⟨⟨⟨L,hi⟩,hL,?_⟩⟩⟩
  intro i
  have hstart : e i ∈ P.noncores := by
    rw [← he i]
    exact P.selected_noncore (L i).property
  have hend : C.root 0 (e i) = z i := by
    unfold ShortTrees.Children.root
    rw [(follow_law (C.down 0) _).1 hstart,hC,(follow_law (C.down 0) _).2 (hh i).2.1]
  change P.owner (C.root 0 (L i).val) = i.1
  rw [he,hend]
  exact P.owner_of i.1 (mem_filter.mp (hz i).2).2

end

end Chvatal.V49.Quant.Prepared.Starts

end

/- Chvatal.V49.Trees.Connections -/
section

/-!
# Keeping the sixteen systems of connections apart

For each index we allow the full region of its six layers and all
vertices used by its connecting paths. Only a subset of the region
will be needed in the restored tree.
-/

namespace Chvatal.V49.Quant.Prepared.Starts

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.Starts)

lemma parity_eq : T.partition none = T.paritySet := Trees.parity T.Y

structure Connections where
  next : T.Routes
  codes : Labels T.paritySet 1400 (T.destination next)
  paths : Option (Fin 15) → Finset (Route P.carrier)
  links : ∀ i, Links P.localGraph (T.partition i) (T.block codes.block i) (paths i)
  short : ∀ i, ∀ p ∈ paths i, Join.Short P.localGraph (T.partition i) P.room.link p
  separate : ∀ {i j p q}, p ∈ paths i → q ∈ paths j →
    (i,p) ≠ (j,q) → Disjoint p.used q.used

namespace Connections

variable {T} (J : T.Connections)

def used (i : Option (Fin 15)) := T.region i ∪ (J.paths i).biUnion Route.used

def placed (i : Option (Fin 15)) := (J.used i).image (inclusion P.reserves.host.selected)

lemma routes (i) : Modules.Routes P.localGraph (T.partition i) P.room.link (J.paths i) := by
  refine ⟨J.short i,?_⟩
  intro p hp q hq z hz hz'
  by_contra hn
  exact disjoint_left.mp (J.separate hp hq (fun h ↦ hn (Prod.mk.inj h).2)) hz hz'

lemma classify (i) (v) (hv : v ∈ J.used i) :
    v ∈ T.region i ∨ v ∈ P.room.link ∧ ∃ p ∈ J.paths i, v ∈ p.used := by
  rcases mem_union.mp hv with h|h
  · exact .inl h
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp h
  have hh := J.short i p hp
  rcases mem_insert.mp hv with rfl|hs
  · exact .inl (T.partition_region i hh.1)
  rcases mem_insert.mp hs with rfl|hs
  · exact .inl (T.partition_region i hh.2.1)
  exact .inr ⟨(mem_sdiff.mp (hh.inside.1 hs)).1,p,hp,hv⟩

lemma apart : Pairwise fun i j ↦ Disjoint (J.used i) (J.used j) := by
  intro i j hn
  refine disjoint_left.mpr ?_
  intro v hv hw
  rcases J.classify i v hv with h|⟨h,p,hp,hv'⟩ <;>
    rcases J.classify j v hw with k|⟨k,q,hq,hw'⟩
  · exact disjoint_left.mp (T.region_disjoint hn) h k
  · exact disjoint_left.mp P.room.base_link (T.region_subset i h) k
  · exact disjoint_left.mp P.room.base_link (T.region_subset j k) h
  · exact disjoint_left.mp (J.separate hp hq (fun e ↦ hn (Prod.mk.inj e).1)) hv' hw'

lemma placed_apart : Pairwise fun i j ↦ Disjoint (J.placed i) (J.placed j) := by
  intro i j hn
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,he⟩ := mem_image.mp hw
  exact disjoint_left.mp (J.apart hn) ha ((inclusion _).injective he ▸ hb)

lemma placed_subset (i) : J.placed i ⊆ P.reserves.host.selected \ {x,y} := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  rcases J.classify i a ha with h|h
  · exact P.room.base_in (mem_image_of_mem _ (T.region_subset i h))
  · exact mem_sdiff.mpr ⟨a.property,fun hm ↦ (mem_sdiff.mp h.1).2 (mem_part.mpr hm)⟩

lemma placed_free (i) : Disjoint (J.placed i) T.targets := by
  refine disjoint_left.mpr ?_
  intro v hv ht
  have hz := T.host_only (mem_inter.mpr ⟨ht,(mem_sdiff.mp (J.placed_subset i hv)).1⟩)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,he⟩ := mem_image.mp hz
  obtain rfl := (inclusion P.reserves.host.selected).injective he
  rcases J.classify i b ha with h|h
  · exact disjoint_left.mp (T.region_zone i) h hb
  · exact disjoint_left.mp P.room.base_link (T.draw.subset _ hb) h.1

lemma path_placed (i) {p} (hp : p ∈ J.paths i) {v} (hv : v ∈ p.used) :
    v.val ∈ J.placed i :=
  mem_image_of_mem _ (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,hv⟩))

end Connections

end

end Chvatal.V49.Quant.Prepared.Starts

end

/- Chvatal.V49.Trees.Parity -/
section

/-!
# Parity paths through the marked edge

Extend the short routes at both ends by following the preferred child.
Their original vertices lie outside the cores and avoid the targets of
all child edges. The extended routes therefore remain disjoint. They
connect the module labels and avoid the second marked vertex, so the
compulsory edge can be redirected before balancing the path ends.
-/

namespace Chvatal.V49.Quant.Prepared.Starts

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.Starts) (C : T.Routes)
    (D : Modules.Labels T.paritySet 1400 (T.destination C))
    (K : Finset (Route P.carrier))

lemma parity_spans (hk : Links P.localGraph T.paritySet D.block K)
    (c : ↥P.reserves.host.modules → Bool)
    (h : ∀ p : ↥K, c (T.destination C p.val.start) = c (T.destination C p.val.stop)) :
    ∀ a b, c a = c b := by
  have hh := hk.joins (fun v ↦ c (T.destination C v))
    (fun v _ w _ he ↦ congrArg c ((D.block_eq v w).mp he))
    (fun p hp ↦ h ⟨p,hp⟩)
  intro a b
  have he := hh _ (D.mem (a,0)) _ (D.mem (b,0))
  change c (T.destination C (D.code (a,0))) = c (T.destination C (D.code (b,0))) at he
  rwa [D.right,D.right] at he

lemma parity_chains (hk : Links P.localGraph T.paritySet D.block K)
    (hr : Modules.Routes P.localGraph T.paritySet P.room.link K)
    (X : Set V) (ht : (↑T.targets : Set V) ⊆ X)
    (hu : ∀ p ∈ K, ∀ v ∈ p.used, v.val ∈ X ∧ v.val ∉ T.targets ∧ v.val ≠ y) :
    ∃ A : Chains C X P.owner ↥K, y ∉ A.active := by
  let e := inclusion P.reserves.host.selected
  let original (p : ↥K) := e '' (↑p.val.used : Set P.carrier)
  let left (p : ↥K) := C.root 0 p.val.start.val
  let right (p : ↥K) := C.root 0 p.val.stop.val
  have outside (p : ↥K) : original p ⊆ (↑P.noncores : Set V) := by
    rintro _ ⟨v,_,rfl⟩
    exact P.selected_noncore v.property
  have apart (p : ↥K) : Disjoint (original p) (↑T.targets : Set V) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    exact (hu _ p.property v hv).2.1
  have separate : Pairwise fun p q ↦ Disjoint (original p) (original q) := by
    intro p q hn
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
    obtain rfl := e.injective he
    exact hn (Subtype.ext (hr.unique _ p.property _ q.property _ hv hw))
  have reach (p : ↥K) : ∃ U, Stretch C (original p) U (left p) (right p) ∧
      left p ∉ P.noncores ∧ right p ∉ P.noncores := by
    have ha := Alternating.short (G := G) e (hr.short _ p.property)
    exact (Stretch.start C ha (apart p)).extend
  choose U hU hn using reach
  refine ⟨⟨U,left,right,fun p ↦ Classical.choice (hU p).choice,
    ?_,?_,?_,hn,?_,?_,T.parity_spans C D K hk⟩,?_⟩
  · intro p q hpq
    exact (hU p).apart (hU q) (separate hpq) (apart p)
  · exact fun p i v hv hm ↦ ((hU p).closed i v hv hm).1
  · intro p
    refine (hU p).subset.trans (Set.union_subset ?_ ht)
    rintro _ ⟨v,hv,rfl⟩
    exact (hu _ p.property v hv).1
  · intro p
    have a := Classical.choice (hU p).choice
    exact ⟨((hU p).subset a.start).resolve_left (fun h ↦ (hn p).1 (outside p h)),
      ((hU p).subset a.stop).resolve_left (fun h ↦ (hn p).2 (outside p h))⟩
  · exact fun p ↦ (hU p).internal (outside p)
  · intro h
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    rcases (hU p).subset hp with h|h
    · obtain ⟨v,hv,he⟩ := h
      exact (hu _ p.property v hv).2.2 he
    · exact T.endpoints.2 h

theorem parity_paths (hk : Links P.localGraph T.paritySet D.block K)
    (hr : Modules.Routes P.localGraph T.paritySet P.room.link K)
    (he : G.Adj x y) (X : Set V) (ht : (↑T.targets : Set V) ⊆ X)
    (hx : x ∈ X) (hy : y ∈ X)
    (hu : ∀ p ∈ K, ∀ v ∈ p.used, v.val ∈ X ∧ v.val ∉ T.targets ∧ v.val ≠ y) :
    ∃ Q : Set (SwitchPath G),
      Cover G (X \ (↑P.coreVertices : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑T.targets : Set V) ∩ (↑P.coreVertices : Set V) ∧
      (∀ i : ↥P.reserves.host.modules, Even ((Access.pairedEnds Q ∩ i.val).ncard)) ∧
      ∃ p ∈ Q, p.graph.Adj x y := by
  let : Nonempty ↥P.reserves.host.modules := ⟨P.owner x⟩
  obtain ⟨A,hoff⟩ := T.parity_chains C D K hk hr X ht hu
  obtain ⟨Q,hQ,hend,heven,hp⟩ := V49.arc_paths A ht he T.endpoints.1 T.endpoints.2 hoff
    (P.selected_noncore P.reserves.host.left_mem)
    (P.selected_noncore P.reserves.host.right_mem) hx hy
  have heq : X ∩ (↑P.noncores : Set V) = X \ (↑P.coreVertices : Set V) := by
    ext v
    simp [Prepared.noncores]
  rw [heq] at hQ
  have hc : Access.pairedEnds Q ⊆ (↑P.coreVertices : Set V) := by
    intro v hv
    by_contra hn
    exact (hend hv).2 (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  refine ⟨Q,hQ,fun _ hv ↦ ⟨(hend hv).1,hc hv⟩,?_,hp⟩
  intro i
  have hu : Access.pairedEnds Q ∩ i.val = Access.pairedEnds Q ∩ {v | P.owner v = i} := by
    ext v
    constructor
    · exact fun h ↦ ⟨h.1,P.owner_of i h.2⟩
    · rintro ⟨hv,ho⟩
      obtain ⟨j,hj⟩ := P.core_module (hc hv)
      have hji : j = i := (P.owner_of j hj).symm.trans ho
      exact ⟨hv,hji ▸ hj⟩
  rw [hu]
  exact heven i

end

end Chvatal.V49.Quant.Prepared.Starts

end

/- Chvatal.V49.Trees.Remainder -/
section

/-!
# Paths on every admissible remainder

The set protected outside the host is independent of the trees.
The host children can lie in the remainder because no restored tree
meets their class. They cannot be path ends since the entire host
lies outside the cores.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

def protectedSet := P.classes .A₀ ∪ P.classes .A₀' ∪ P.classes .A₀'' ∪ P.freeReserve

abbrev Forest := Access.Reserved G (↑P.reserves.host.selected : Set V) (Fin 15)

def rest (D : P.Forest) :=
  (↑P.reserves.host.selected : Set V) \ ⋃ i, (D.tree i).verts

def InitialPaths (D : P.Forest) : Prop :=
  x ∈ P.rest D ∧ y ∈ P.rest D ∧
  ∀ X : Set V, (↑P.protectedSet : Set V) ∪ P.rest D ⊆ X →
    ∃ Q : Set (SwitchPath G),
      Cover G (X \ (↑P.coreVertices : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑P.protectedSet : Set V) ∩ (↑P.coreVertices : Set V) ∧
      (∀ i : ↥P.reserves.host.modules, Even ((Access.pairedEnds Q ∩ i.val).ncard)) ∧
      ∃ p ∈ Q, p.graph.Adj x y

lemma protected_free : Disjoint P.protectedSet P.reserves.host.selected :=
  disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨P.class_host _,P.class_host _⟩,P.class_host _⟩,P.free_host⟩

namespace Starts

variable {P} (T : P.Starts)

lemma target_eq : T.targets = T.zone ∪ P.protectedSet := by
  ext
  simp only [targets,childTargets,protectedSet,mem_union]
  tauto

namespace Connections

variable {T} (J : T.Connections) (D : P.Forest)
    (hd : ∀ i, (D.tree i).verts ⊆ (↑(J.placed (some i)) : Set V))

include hd in
lemma free_pair : x ∈ P.rest D ∧ y ∈ P.rest D := by
  have hh (v) (hv : v ∈ P.reserves.host.selected) (hm : v ∈ ({x,y} : Finset V)) :
      v ∈ P.rest D := by
    refine ⟨hv,?_⟩
    intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact (mem_sdiff.mp (J.placed_subset _ (hd i hi))).2 hm
  exact ⟨hh x P.reserves.host.left_mem (by simp),hh y P.reserves.host.right_mem (by simp)⟩

include hd in
lemma parity_rest : (↑(J.placed none) : Set V) ⊆ P.rest D := by
  intro v hv
  refine ⟨(mem_sdiff.mp (J.placed_subset _ hv)).1,?_⟩
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  exact disjoint_left.mp (J.placed_apart (show some i ≠ none by simp)) (hd i hi) hv

include hd in
lemma zone_rest : (↑T.zone : Set V) ⊆ P.rest D := by
  intro v hv
  refine ⟨(mem_sdiff.mp (T.zone_subset hv)).1,?_⟩
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  have ht : v ∈ T.targets := by rw [T.target_eq]; exact mem_union_left _ hv
  exact disjoint_left.mp (J.placed_free _) (hd i hi) ht

include hd in
theorem initial_paths (he : G.Adj x y) : P.InitialPaths D := by
  obtain ⟨hx,hy⟩ := J.free_pair D hd
  refine ⟨hx,hy,?_⟩
  intro X hX
  have ht : (↑T.targets : Set V) ⊆ X := by
    rw [T.target_eq,coe_union]
    exact Set.union_subset ((J.zone_rest D hd).trans (fun _ hv ↦ hX (.inr hv)))
      (fun _ hv ↦ hX (.inl hv))
  have hk := J.links none
  have hr := J.routes none
  rw [T.parity_eq] at hk hr
  have hu : ∀ p ∈ J.paths none, ∀ v ∈ p.used, v.val ∈ X ∧ v.val ∉ T.targets ∧ v.val ≠ y := by
    intro p hp v hv
    have hh := J.path_placed none hp hv
    refine ⟨hX (.inr (J.parity_rest D hd hh)),disjoint_left.mp (J.placed_free _) hh,?_⟩
    intro h
    exact (mem_sdiff.mp (J.placed_subset _ hh)).2 (by simp [h])
  obtain ⟨Q,hQ,hend,hp⟩ := T.parity_paths J.next J.codes (J.paths none) hk hr he X ht
    (hX (.inr hx)) (hX (.inr hy)) hu
  refine ⟨Q,hQ,?_,hp⟩
  intro v hv
  obtain ⟨hv',hc⟩ := hend hv
  rw [T.target_eq,coe_union] at hv'
  exact ⟨hv'.resolve_left (fun h ↦ (mem_sdiff.mp (P.selected_noncore
    (mem_sdiff.mp (T.zone_subset h)).1)).2 hc),hc⟩

end Connections

end Starts

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Trees.Assembly -/
section

/-!
# The reserved trees and the initial paths

We restore one binary tree at each node, then keep a spanning tree.
The designated vertices in each half of the root set still have
degree at most two. All parity paths avoid the fifteen trees.
-/

namespace Chvatal.V49.Quant.Prepared.Starts

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.Starts)

theorem connections : Nonempty T.Connections := by
  obtain ⟨C,⟨D⟩⟩ := T.labels
  have hb : Large (T.partition none) 1400 D.block := by rw [T.parity_eq]; exact D.large
  obtain ⟨K,hl,hs,hd⟩ := T.join hb
  exact ⟨⟨C,D,K,hl,hs,hd⟩⟩

def roots (i : Fin 15) := (Trees.layers T.Y i 0).image (inclusion P.reserves.host.selected)

lemma halves (i : Fin 15) :
    T.roots i = T.outerSet (some (i,false)) ∪ T.outerSet (some (i,true)) := by
  rw [roots,Trees.layers,Trees.roots,image_union]
  rfl

lemma apart_halves (i : Fin 15) :
    Disjoint (T.outerSet (some (i,false))) (T.outerSet (some (i,true))) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,he⟩ := mem_image.mp hw
  obtain rfl := (inclusion P.reserves.host.selected).injective he
  exact Finset.disjoint_left.mp (T.draw.parts_disjoint
    (show (some (i,false) : Trees.Split) ≠ some (i,true) by simp)) ha hb

lemma support_region (i : Fin 15) :
    (T.family i).support ⊆ T.region (some i) :=
  (T.family i).support_subset.trans (biUnion_subset.mpr fun r _ ↦ T.region_in (some i) r)

namespace Connections

variable {T} (J : T.Connections)

lemma tree (i : Fin 15) :
    ∃ S : G.Subgraph, S.verts ⊆ (↑(J.placed (some i)) : Set V) ∧ S.coe.IsTree ∧
      Access.Subcubic S ∧ (↑(T.roots i) : Set V) ⊆ S.verts ∧
      ∀ v ∈ T.roots i, (S.neighborSet v).ncard ≤ 2 := by
  have hL : Disjoint P.room.link (T.family i).support :=
    P.room.base_link.symm.mono_right ((T.support_region i).trans (T.region_subset _))
  obtain ⟨S,hs,ht,hc,hl⟩ := Trees.Layered.restore (G := G)
    (e := inclusion P.reserves.host.selected) (T.family i) (J.routes (some i))
    (J.links (some i)) (T.partition_nonempty (some i)) hL
  refine ⟨S,?_,ht,hc,?_,?_⟩
  · rw [hs]
    rintro _ ⟨v,hv,rfl⟩
    exact mem_image_of_mem _ (union_subset_union (T.support_region i) (Subset.refl _) hv)
  · rw [hs]
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact ⟨u,mem_union_left _ ((T.family i).start_support ((T.family i).roots_start hu)),rfl⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact hl u hu

theorem forest :
    ∃ D : P.Forest, (∀ i, (D.tree i).verts ⊆ (↑(J.placed (some i)) : Set V)) ∧
      ∀ i, D.targets i = (↑(T.roots i) : Set V) := by
  choose S hs ht hc hr hl using J.tree
  have sub (i) : (S i).verts ⊆ (↑P.reserves.host.selected : Set V) :=
    fun _ h ↦ (mem_sdiff.mp (J.placed_subset _ (hs i h))).1
  have dis : Pairwise fun i j ↦ Disjoint (S i).verts (S j).verts := by
    intro i j hn
    have hh := J.placed_apart (show some i ≠ some j from fun h ↦ hn (Option.some.inj h))
    exact Set.disjoint_left.mpr fun _ h k ↦ disjoint_left.mp hh (hs i h) (hs j k)
  exact ⟨⟨S,fun i ↦ ↑(T.roots i),sub,dis,ht,hc,hr,hl⟩,hs,fun _ ↦ rfl⟩

end Connections

end

end Chvatal.V49.Quant.Prepared.Starts

end

/- Chvatal.V49.Trees.Prepared -/
section

/-!
# The numerical construction through the parity adjustment

The first result puts the two conclusions concerning trees and paths
on the same data. The choice of the remainder comes after the trees.
The initial paths contain the prescribed edge, but the work of extending
them through the cores and joining them into a cycle is still required.
-/

namespace Chvatal.V49.Quant

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

namespace Prepared

variable (P : Prepared G x y)

structure TreesAndPaths where
  forest : P.Forest
  halves : Fin 15 → Bool → Finset V
  split : ∀ i, forest.targets i = (↑(halves i false ∪ halves i true) : Set V)
  apart : ∀ i, Disjoint (halves i false) (halves i true)
  access : ∀ i b v, ξ*f₀ ≤ ((offers P.reserves.host.factor (halves i b) v).card : ℝ)
  paths : P.InitialPaths forest

theorem trees_and_paths (he : G.Adj x y) : Nonempty P.TreesAndPaths := by
  obtain ⟨T⟩ := P.starts
  obtain ⟨J⟩ := T.connections
  obtain ⟨D,hd,hs⟩ := J.forest
  refine ⟨⟨D,fun i b ↦ T.outerSet (some (i,b)),?_,T.apart_halves,
    fun i b ↦ T.outside (some (i,b)),J.initial_paths D hd he⟩⟩
  intro i
  rw [hs,T.halves]

end Prepared

theorem prepare_paths (ht : Tough G (10^52)) (ho : 10^52+1 ≤ Nat.card V) (he : G.Adj x y) :
    ∃ P : Prepared G x y, Nonempty P.TreesAndPaths := by
  obtain ⟨P⟩ := prepare ht ho x y
  exact ⟨P,P.trees_and_paths he⟩

theorem paths_iff :
    Theorem_1_2.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        Chvatal.Host G (10^52) → MaximalAtOrder G →
        2 * 10^52 * (10^52 + 1) ≤ Nat.card V →
        (∃ I : Set V, G.IsIndepSet I ∧ 2 * 10^52 ≤ I.ncard) →
        ∀ x y, G.Adj x y → ∀ P : Prepared G x y, ∀ _ : P.TreesAndPaths, V49.Through G x y := by
  rw [remaining_iff]
  constructor
  · intro h V _ _ G ht hm ho hi x y he P _
    exact h G ht hm ho hi x y he P
  intro h V _ _ G ht hm ho hi x y he P
  obtain ⟨D⟩ := P.trees_and_paths he
  exact h G ht hm ho hi x y he P D

end

end Chvatal.V49.Quant

end
