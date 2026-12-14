import Chvatal.Modules.Reps

/-!
# The cost of the 412 simultaneous joins

The path length and the toughness of the selected linking
set are absolute. No parameter of the host graph enters
their choice.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n t f : ℕ} {r : Plan.{u}} {L : Layout G H l r}

structure Affordable (n t : ℕ) : Prop where
  pos : 1 ≤ t
  cost : 4 * (412:ℝ) * ((2 + 1 / (base n / 4)) / t +
    (1 + 1 / (1 / 200)) / ((n:ℝ) + 1)) ≤ 1

lemma affordable : ∃ n t : ℕ, Affordable n t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8 * (412:ℝ) * (1 + 1 / (1 / 200)))
  obtain ⟨t,ht⟩ := exists_nat_gt (8 * (412:ℝ) * (2 + 1 / (base n / 4)))
  have hb := base_pos n
  have ht' : (0:ℝ) < t := lt_trans (by positivity) ht
  have hc : 4 * (412:ℝ) * ((2 + 1 / (base n / 4)) / t) ≤ 1 / 2 := by
    rw [← mul_div_assoc,div_le_iff₀ ht']
    linarith only [ht]
  have hc' : 4 * (412:ℝ) * ((1 + 1 / (1 / 200)) / ((n:ℝ) + 1)) ≤ 1 / 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hn]
  exact ⟨n,t,by exact_mod_cast ht',by rw [mul_add]; linarith only [hc,hc']⟩

def Affordable.join (h : Affordable n t) (hf : 0 < f) : Join.Parameters where
  f := f
  j := 412
  m := n+1
  D := 0
  t := t
  μ := base n / 4
  lam := 1/200
  hf := hf
  hj := by decide
  hm := Nat.succ_pos _
  ht := by exact_mod_cast (show 0 < t from h.pos)
  hμ := div_pos (base_pos _) (by norm_num)
  hlam := by norm_num
  cost := by simpa using h.cost

theorem tree_constants :
    ∃ n t s ℓ : ℕ, Affordable n t ∧ 1 ≤ (s:ℝ) * (base n / 8000) ∧
      Palette.{u,0} (base n) (mass n) ℓ := by
  obtain ⟨n,t,h⟩ := affordable
  have hp := base_pos n
  obtain ⟨s,hs⟩ := exists_nat_gt (1 / (base n / 8000))
  rw [div_lt_iff₀ (by positivity)] at hs
  obtain ⟨ℓ,hℓ⟩ := Probabilities.palette.{u,0} (masses n)
    ((base_le n).trans (by norm_num))
  exact ⟨n,t,s,ℓ,h,hs.le,hℓ⟩

namespace Layout.Classes

variable {Y : TreeColor n → Finset L.EVertex} (h : L.Classes (mass n) Y (.inr false))

include h in
lemma paths (i : Fin 411) :
    Nonempty (Paths (G.induce (↑L.E : Set V)) (bands Y i)) := by
  apply Modules.paths
  · intro j k hn
    exact h.disjoint (show (Sum.inl (i,j) : TreeColor n) ≠ .inl (i,k) from
      fun he ↦ hn (Prod.mk.inj (Sum.inl.inj he)).2)
  · intro j
    obtain ⟨e,he⟩ := h.matching i j
    exact ⟨e,fun x ↦ L.outside.sub (he x)⟩

include h in
lemma input [Nonempty V] (ha : Affordable n r.Q') (c : TreeColor n)
    {P : Finset L.EVertex} {b : L.EVertex → L.EVertex}
    (hl : Large P (n+1) b) (hs : Y c ⊆ P) (hu : P ⊆ L.free) :
    Join.Input (ha.join r.factor_positive) (G.induce (↑L.E : Set V))
      L.localFactor P L.selected b := by
  have hpos := r.factor_positive
  have hb : ∀ x, base n / 4 * r.f ≤ ((offers L.localFactor P x).card : ℝ) := by
    intro x
    have hh := (h.factor c x).1
    have hi : ((offers L.localFactor (Y c) x).card : ℝ) ≤ (offers L.localFactor P x).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))
    linarith only [hh,hi,mul_le_mul_of_nonneg_right ((masses n).lower c)
      (Nat.cast_nonneg r.f)]
  refine ⟨L.outside.sub,fun x ↦ (L.outside.regular x).le,hl,?_,?_,fun x _ ↦ hb x,?_,?_⟩
  · let v := Classical.arbitrary V
    have hc : 0 < (offers L.factor ((Y c).image (inclusion L.E)) v).card := by
      have hh := (masses n).pos.trans_le ((masses n).lower c)
      exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < mass n c * r.f / 8000) (h.host c v))
    obtain ⟨_,hx⟩ := card_pos.mp hc
    obtain ⟨x,hx,_⟩ := mem_image.mp (mem_filter.mp hx).1
    exact ⟨x,hs hx⟩
  · exact Or.inr (disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (hu hx)).2)
  · intro x _
    change (1/200 : ℝ) * r.f ≤ _
    linarith only [(L.outside.localBounds x).1]
  · intro S hS
    change (r.Q' : ℝ) * _ ≤ _
    exact_mod_cast L.outside.tough S hS

end Layout.Classes

end

end Chvatal.Modules

/-!
# Joining all path families and the parity classes

Use a single host in the simultaneous joining lemma. The
first index is the parity partition. All other partitions
come from the matched layers. The internal vertices of the
joining routes lie in the selected set, and all route
endpoints are distinct.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {H : ℕ → ℕ} {l n : ℕ} {r : Plan.{u}} {L : Layout G H l r}

lemma joint {a : Join.Parameters} (hD : a.D = 0)
    {X : Finset V} {P : Fin a.j → Finset V} {b : Fin a.j → V → V}
    (h : ∀ i, Join.Input a G F (P i) X (b i))
    (hd : ∀ i, Disjoint X (P i)) :
    ∃ K : Fin a.j → Finset (Route V), Separate K ∧
      ∀ i, Links G (P i) (b i) (K i) ∧ ∀ p ∈ K i, Join.Short G (P i) X p := by
  let D : Join.Family a V Unit := {
    G := G, F := F
    scope := fun _ ↦ univ
    L := fun _ ↦ X
    P := fun i ↦ P i.2
    b := fun i ↦ b i.2
    separate := fun i j h ↦ False.elim (h (Subsingleton.elim _ _))
    supportL := fun _ ↦ subset_univ _
    supportP := fun _ ↦ subset_univ _
    input := fun i ↦ h i.2
    outside := fun _ j _ ↦ (hd j.2).mono_left sdiff_subset
    lists := ∅
    frequency := by simp [Join.Together,hD] }
  obtain ⟨T,_,_,hl,hs,hk,_⟩ := D.join
  exact ⟨_,hk (),fun i ↦ ⟨hl ((),i),hs ((),i)⟩⟩

namespace Layout

abbrev onE (L : Layout G H l r) := G.induce (↑L.E : Set V)

variable {Y : TreeColor n → Finset L.EVertex} {g : L.EVertex → ↥L.modules}

structure Joined (L : Layout G H l r) (Y : TreeColor n → Finset L.EVertex)
    (g : L.EVertex → ↥L.modules) where
  rows : ∀ i, Paths L.onE (bands Y i)
  labels : Labels (Y (.inr true)) (n+1) g
  routes : Fin 412 → Finset (Route L.EVertex)
  separate : Separate routes
  linking : ∀ i, Links L.onE (rows i).support (rows i).block (routes i.succ)
  short : ∀ i, ∀ p ∈ routes i.succ, Join.Short L.onE (rows i).support L.selected p
  parity : Links L.onE (Y (.inr true)) labels.block (routes 0)
  small : ∀ p ∈ routes 0, Join.Short L.onE (Y (.inr true)) L.selected p

lemma Classes.joined [Nonempty V] (h : L.Classes (mass n) Y (.inr false))
    (ha : Affordable n r.Q') (A : Labels (Y (.inr true)) (n+1) g) :
    Nonempty (L.Joined Y g) := by
  let D (i : Fin 411) := Classical.choice (h.paths i)
  let P : Fin 412 → Finset L.EVertex := Fin.cases (Y (.inr true)) (fun i ↦ (D i).support)
  let b : Fin 412 → L.EVertex → L.EVertex := Fin.cases A.block (fun i ↦ (D i).block)
  have hsub (i : Fin 411) : (D i).support ⊆ L.free := by
    intro x hx
    obtain ⟨⟨y,j⟩,_,rfl⟩ := mem_image.mp hx
    exact h.subset _ ((D i).belongs y j)
  have hi (j : Fin 412) :
      Join.Input (ha.join r.factor_positive) L.onE L.localFactor (P j) L.selected (b j) := by
    cases j using Fin.cases with
    | zero => exact h.input ha _ A.large (by rfl) (h.subset (.inr true))
    | succ i =>
      simp only [P,b,Fin.cases_succ]
      exact h.input ha (.inl (i,0)) (D i).large (D i).start_subset (hsub i)
  have hd (j : Fin 412) : Disjoint L.selected (P j) := by
    have hh : P j ⊆ L.free := by
      cases j using Fin.cases with
      | zero => exact h.subset _
      | succ i => simpa [P] using hsub i
    exact disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (hh hy)).2 hx
  obtain ⟨K,hK,hl⟩ := joint (a := ha.join r.factor_positive)
    (P := P) (b := b) rfl hi hd
  refine ⟨⟨D,A,K,hK,?_,?_,(hl (0 : Fin 412)).1,(hl (0 : Fin 412)).2⟩⟩
  · intro i
    simpa only [P,b,Fin.cases_succ] using (hl i.succ).1
  · intro i
    simpa only [P,Fin.cases_succ] using (hl i.succ).2

end Layout

end

end Chvatal.Modules

/-!
# Simultaneous preparation of the trees

The only child targets in the first set belong to the
reserved class. All other targets belong to the protected
set. On the final partition every module occurs as a label.
-/

namespace Chvatal.Modules.Layout

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n s : ℕ} {r : Plan.{u}} {L : Layout G H l r}
    {C : Type*} [Fintype C] {p : C → ℝ} {a : ℝ} {R : ℕ}
    {Z : C → Finset V} {Y : TreeColor n → Finset L.EVertex} {b c d : C}

def protectedSet (L : Layout G H l r) (A B D : Finset V) := (A ∪ (L.safe ∪ B)) ∪ D

structure Prepared (L : Layout G H l r) [Nonempty ↥L.modules]
    (Y : TreeColor n → Finset L.EVertex) (S : Finset V) where
  cuts : Classes L (mass n) Y (.inr false)
  outside : Disjoint S L.E
  next : ShortTrees.Children G (L.insideSet Y ∪ S) L.noncores 4
  joined : L.Joined Y (label next)

lemma prepare [Nonempty V] [Nonempty ↥L.modules]
    (hz : L.Shades p Z R) (hp : Probabilities p a)
    (hb : p b = 1/8) (hc : p c = 1/8) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hy : L.Classes (mass n) Y (.inr false))
    (ha : Affordable n r.Q') (hs : 1 ≤ (s:ℝ) * (base n / 8000))
    (hf : (((n+1)*s : ℕ) : ℝ) ≤ p d * r.f / 4) :
    Nonempty (L.Prepared Y (L.protectedSet (Z b) (Z c) (Z d))) := by
  let S := L.protectedSet (Z b) (Z c) (Z d)
  let T := L.targets Y (Z b) (Z c)
  obtain ⟨A⟩ := representatives hy hz hp d hs hf
  have hd := L.available_disjoint (hz.1.1 d)
  have ht : Disjoint T (Z d) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hd.1.symm.mono_left (L.inside_E Y),hz.1.2.1 hbd⟩,
      disjoint_union_left.mpr ⟨hd.2.symm.mono_left L.safe_removed,hz.1.2.1 hcd⟩⟩
  have he : T ∪ Z d = L.insideSet Y ∪ S := by
    simp [T,S,targets,protectedSet,union_assoc]
  have hC : ∃ K : ShortTrees.Children G (L.insideSet Y ∪ S) L.noncores 4,
      Nonempty (Labels (Y (.inr true)) (n+1) (label K)) := by
    rw [← he]
    exact use_reps A (hz.five hp hb hc hbc hy) ht
  obtain ⟨K,⟨D⟩⟩ := hC
  obtain ⟨J⟩ := hy.joined ha D
  refine ⟨⟨hy,?_,K,J⟩⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨(L.available_disjoint (hz.1.1 b)).1,disjoint_union_left.mpr
      ⟨L.removed_E.mono_left L.safe_removed,(L.available_disjoint (hz.1.1 c)).1⟩⟩,hd.1⟩

end

end Chvatal.Modules.Layout
