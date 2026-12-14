import Chvatal.Access.Core
import Chvatal.Access.Exits
import Chvatal.Access.Levels
import Chvatal.Access.Parents
import Chvatal.Access.Patch
import Chvatal.Access.Rooted
import Chvatal.Access.Rounds
import Chvatal.Cells.Assignment
import Chvatal.Conflict.Exchange
import Chvatal.Strands.Complete.Remainder
import Mathlib.Data.Set.Card
import V49Switch

/- Chvatal.V49.Supply.LowCore -/
section

/-!
# Keeping a dense part of each level-one patch

The graph K combines the disjoint patches. The set D consists of
available switch vertices in those patches. Maximizing a single
degree score on D outside the forbidden set gives minimum degree
ten billion. Comparing with the whole available set controls the
total number of incidences at deleted vertices.
-/

namespace Chvatal.V49.Supply.Low

open Chvatal.Access MakeSwitch Quant SimpleGraph Finset
open scoped Classical

universe u

def limit : ℕ := 227 * 10^18
def loss : ℕ := 83 * 10^20

def OneSwitch : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V),
    Fintype.card V ≤ height 1 → (∀ x, 10^10 ≤ (G.neighborSet x).ncard) →
    ∃ T : AccessedSwitch G v, T.vertices.ncard ≤ limit

variable {V : Type u} {I : Type*} {G K : SimpleGraph V} {D S L X Y : Set V}

def leaves (W : I → Rooted G) : Set V := {x | ∃ i, x ∈ (W i).leaves}

structure Data (G K : SimpleGraph V) (S D L : Set V) : Prop where
  sub : K ≤ G
  domain : D ⊆ S
  patch : ∀ x ∈ D, ∃ C : Set V, x ∈ C ∧ C.ncard ≤ height 1 ∧ ∀ z ∈ C, K.neighborSet z ⊆ C
  lower : ∀ x ∈ D ∪ L, 236 * b ≤ 1000 * (K.neighborSet x ∩ D).ncard
  upper : ∀ x ∈ D, 1000 * (K.neighborSet x ∩ D).ncard ≤ 331 * f
  few : ∀ x ∈ D, 1000 * (K.neighborSet x ∩ L).ncard ≤ 934 * (K.neighborSet x ∩ D).ncard

variable [Fintype V]

lemma arcs_mono (K : SimpleGraph V) (X : Set V) {Y Z : Set V} (h : Y ⊆ Z) :
    arcs K X Y ≤ arcs K X Z := by
  exact sum_le_sum fun _ _ ↦ Set.ncard_le_ncard (Set.inter_subset_inter_right _ h)

namespace Data

variable (P : Data G K S D L)

include P in
lemma lower_arcs {A : Set V} (ha : A ⊆ D ∪ L) :
    236 * b * A.ncard ≤ 1000 * arcs K A D := by
  rw [Set.ncard_eq_toFinset_card',mul_comm (236*b),← smul_eq_mul,← sum_const]
  unfold arcs
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦ P.lower x (ha (Set.mem_toFinset.mp hx))

include P in
lemma upper_arcs {A : Set V} (ha : A ⊆ D) :
    1000 * arcs K A D ≤ 331 * f * A.ncard := by
  rw [Set.ncard_eq_toFinset_card',mul_comm (331*f),← smul_eq_mul A.toFinset.card (331*f),
    ← sum_const]
  unfold arcs
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦ P.upper x (ha (Set.mem_toFinset.mp hx))

include P in
lemma few_arcs {A : Set V} (ha : A ⊆ D) :
    1000 * arcs K A L ≤ 934 * arcs K A D := by
  unfold arcs
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun x hx ↦ P.few x (ha (Set.mem_toFinset.mp hx))

include P in
lemma retained (X : Set V) :
    ∃ Y ⊆ D \ X, (∀ x ∈ Y, 10^10 ≤ (K.neighborSet x ∩ Y).ncard) ∧
      870 * arcs K (D \ Y) D ≤ 1870 * arcs K (D ∩ X) D := by
  obtain ⟨Y,hy,hbest⟩ := exists_best K 1 (4 * 10^10) (D \ X)
  refine ⟨Y,hy,fun x hx ↦ ?_,?_⟩
  · have := hbest.degree hy x hx
    omega
  let Z := (D \ X) \ Y
  let B := D ∩ X
  have hz : Z ⊆ D := Set.sdiff_subset.trans Set.sdiff_subset
  have he : D \ B = D \ X := by ext; simp [B]
  have hu : D \ Y = B ∪ Z := by
    ext x
    have := @hy x
    simp only [B,Z,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at *
    tauto
  have hdis : Disjoint B Z := Set.disjoint_left.mpr fun _ hx hz ↦ hz.1.2 hx.2
  have hc : volume K Z + 2 * arcs K Z Y ≤ 2 * 10^10 * Z.ncard := by
    have h := hbest (D \ X) Set.Subset.rfl
    rw [volume_split K hy,arcs_symm K Y,← Set.ncard_sdiff_add_ncard_of_subset hy] at h
    unfold Z
    linarith only [h]
  have hi : arcs K Z D = arcs K Z B + (arcs K Z Y + volume K Z) := by
    rw [arcs_split K Z (show B ⊆ D from Set.inter_subset_left),he,arcs_split K Z hy]
    rfl
  have hb : arcs K Z B ≤ arcs K B D := by
    rw [arcs_symm]
    exact arcs_mono K B hz
  have hl := P.lower_arcs (hz.trans Set.subset_union_left)
  rw [hu,arcs_union K hdis]
  change _ ≤ 1870 * arcs K B D
  unfold b at hl
  linarith only [hi,hb,hl,hc,Nat.zero_le (arcs K Z Y)]

def missed (K : SimpleGraph V) (L Y : Set V) := L ∩ unreachable K Y

include P in
lemma missed_bound (hy : Y ⊆ D)
    (hc : 870 * arcs K (D \ Y) D ≤ 1870 * arcs K (D ∩ X) D) :
    (missed K L Y).ncard ≤ loss * X.ncard := by
  let A := missed K L Y
  have hzero : arcs K A Y = 0 := by
    apply sum_eq_zero
    intro x hx
    have h := (show x ∈ missed K L Y from Set.mem_toFinset.mp hx).2
    rw [Set.eq_empty_of_forall_notMem
      (show ∀ z, z ∉ K.neighborSet x ∩ Y from fun z hz ↦ h ⟨z,hz.2,hz.1⟩),Set.ncard_empty]
  have hl := P.lower_arcs (show A ⊆ D ∪ L from Set.inter_subset_left.trans Set.subset_union_right)
  rw [arcs_split K A hy,hzero,zero_add,arcs_symm] at hl
  have hs := arcs_mono K (D \ Y) (show A ⊆ L from Set.inter_subset_left)
  have he := P.few_arcs (show D \ Y ⊆ D from Set.sdiff_subset)
  have hu := P.upper_arcs (show D ∩ X ⊆ D from Set.inter_subset_left)
  have hx : (D ∩ X).ncard ≤ X.ncard := Set.ncard_le_ncard Set.inter_subset_right
  change A.ncard ≤ loss * X.ncard
  unfold b at hl
  unfold f at hu
  unfold loss
  linarith only [hl,hs,he,hc,hu,hx,Nat.zero_le X.ncard]

end Data

end Chvatal.V49.Supply.Low

end

/- Chvatal.V49.Supply.LowOffer -/
section

/-!
# An option for each reachable leaf

At a surviving neighbor restrict to its own patch for the switch
theorem. The edge from the leaf prefixes the access. The option
records only the owner and the sets of reserved vertices, so there
are finitely many options even before choosing the witnessing walks.
-/

namespace Chvatal.V49.Supply.Low

open Chvatal.Access Quant SimpleGraph Finset
open scoped Classical

universe u

variable {V : Type u} {I : Type*} {G K F : SimpleGraph V} {D S L X Y : Set V}
    {U Z : Fin 15 → Set V} {W : I → Rooted G}

def Witness (W : I → Rooted G) (S : Set V) (F : SimpleGraph V) (U : Fin 15 → Set V)
    (i : I) (A : Set V) (B : Fin 15 → Set V) : Prop :=
  ∃ c : RootedChoice (W i) S ∅, c.tail.vertices \ {c.leaf} ⊆ A ∧
    ∀ j, ∃ p : c.item.switch.exits → V, Function.Injective p ∧
      ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j ∧ p x ∈ B j

structure Offer (W : I → Rooted G) (S : Set V) (F : SimpleGraph V) (U : Fin 15 → Set V) where
  owner : I
  used : Set V
  targets : Fin 15 → Set V
  nonempty : used.Nonempty
  small : used.ncard ≤ limit
  three : ∀ j, (targets j).ncard ≤ 3
  witness : Witness W S F U owner used targets

namespace Offer

noncomputable instance [Fintype I] [Fintype V] : Fintype (Offer W S F U) :=
  Fintype.ofInjective (fun a ↦ (a.owner,a.used,a.targets)) (by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h
    simpa using h)

def clash (a b : Offer W S F U) :=
  ¬ Disjoint a.used b.used ∨ ∃ j, ¬ Disjoint (a.targets j) (b.targets j)

lemma self (a : Offer W S F U) : clash a a := by
  obtain ⟨v,hv⟩ := a.nonempty
  exact Or.inl fun h ↦ Set.disjoint_left.mp h hv hv

lemma symmetric (a b : Offer W S F U) (h : clash a b) : clash b a := by
  rcases h with h | ⟨j,h⟩
  · exact Or.inl fun hd ↦ h hd.symm
  · exact Or.inr ⟨j,fun hd ↦ h hd.symm⟩

end Offer

variable [Fintype V]

lemma Data.provide (P : Data G K S D L) (one : OneSwitch.{u})
    (hy : Y ⊆ D \ X) (hmin : ∀ y ∈ Y, 10^10 ≤ (K.neighborSet y ∩ Y).ncard)
    {x : V} (hx : x ∉ S) (hreach : ∃ y ∈ Y, K.Adj x y) :
    ∃ c : PatchChoice G S limit x, Disjoint c.support X := by
  obtain ⟨y,hy',e⟩ := hreach
  obtain ⟨C,hc,hsize,hclosed⟩ := P.patch y (hy hy').1
  let A := Y ∩ C
  have ha : Fintype.card A ≤ height 1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard Set.inter_subset_right).trans hsize
  have hd (z : A) : 10^10 ≤ ((K.induce A).neighborSet z).ncard := by
    rw [induced_degree]
    exact (hmin z.val z.property.1).trans (Set.ncard_le_ncard fun v hv ↦
      ⟨hv.1,hv.2,hclosed z.val z.property.2 hv.1⟩)
  let a : A := ⟨y,hy',hc⟩
  obtain ⟨T,ht⟩ := one (K.induce A) a ha hd
  let g : K.induce A →g G := {
    toFun := Subtype.val
    map_rel' := fun {_ _} h ↦ P.sub h }
  have hg : Function.Injective g := Subtype.val_injective
  have hs : A ⊆ S \ X := fun _ h ↦ ⟨P.domain (hy h.1).1,(hy h.1).2⟩
  refine via_edge (y := g a) hx hs (P.sub e) (T.map g hg) ?_ ?_
  · rw [AccessedSwitch.map_vertices]
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  · rw [AccessedSwitch.map_vertices,Set.ncard_image_of_injective _ hg]
    exact ht

private lemma choose_targets (R : Set V) (hr : R.ncard = 3)
    (hm : ∀ v ∈ R, ∀ j, 3 ≤ (F.neighborSet v ∩ (U j \ Z j)).ncard) (j : Fin 15) :
    ∃ p : R → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j \ Z j := by
  obtain ⟨a,ha⟩ := Cells.assign_connectors (G := F) (R := R) (Z := U j \ Z j) (d := 1)
    (by norm_num : (0 : ℝ) < 3) (fun v hv ↦ by
      rw [Nat.cast_one,one_mul]
      rw [Set.inter_comm]
      exact_mod_cast hm v hv j)
    (fun z _ ↦ by exact_mod_cast (Set.ncard_le_ncard (Set.inter_subset_left
      (s := R) (t := F.neighborSet z))).trans_eq hr)
  refine ⟨fun x ↦ (a (x,0)).val,?_,fun x ↦ ⟨ha (x,0),(a (x,0)).property⟩⟩
  exact fun _ _ he ↦ (Prod.mk.inj (a.injective (Subtype.ext he))).1

lemma make_offer {i : I} {x : V} (hx : x ∈ (W i).leaves) (hav : Disjoint (W i).tree.verts S)
    (c : PatchChoice G S limit x) (hfree : Disjoint c.support X)
    (hm : ∀ v ∈ S \ X, ∀ j, 3 ≤ (F.neighborSet v ∩ (U j \ Z j)).ncard) :
    ∃ a : Offer W S F U, a.owner = i ∧ Disjoint a.used X ∧
      ∀ j, Disjoint (a.targets j) (Z j) := by
  obtain ⟨p,hp⟩ := (W i).isTree.connected.exists_isPath (W i).root ⟨x,hx.1⟩
  let C : RootedChoice (W i) S ∅ :=
    ⟨x,hx,c.item,c.inside,c.subset.trans Set.subset_union_left,p,hp,by simpa using hav⟩
  have hs : C.item.switch.vertices ⊆ c.support := by
    intro v hv
    refine ⟨Or.inl hv,?_⟩
    intro he
    exact Set.disjoint_left.mp hav hx.1 ((show v = x from he) ▸ C.inside_first hv)
  have he : C.item.switch.exits ⊆ S \ X := by
    intro v hv
    have hh := C.item.switch.exits_subset hv
    exact ⟨C.inside_first hh,Set.disjoint_left.mp hfree (hs hh)⟩
  choose q hq hvalid using choose_targets C.item.switch.exits C.item.switch.exits_ncard
    (fun v hv ↦ hm v (he hv))
  have hn : c.support.Nonempty :=
    ⟨C.item.switch.d,hs (C.item.switch.exits_subset (.inl rfl))⟩
  have hc (j) : (Set.range (q j)).ncard ≤ 3 := by
    rw [Set.ncard_range_of_injective (hq j),Nat.card_coe_set_eq,C.item.switch.exits_ncard]
  have hw : Witness W S F U i c.support (fun j ↦ Set.range (q j)) :=
    ⟨C,Set.Subset.rfl,fun j ↦ ⟨q j,hq j,fun v ↦
      ⟨(hvalid j v).1,(hvalid j v).2.1,Set.mem_range_self _⟩⟩⟩
  refine ⟨⟨i,c.support,_,hn,c.small,hc,hw⟩,rfl,hfree,?_⟩
  intro j
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,rfl⟩
  exact (hvalid j v).2.2

end Chvatal.V49.Supply.Low

end

/- Chvatal.V49.Supply.Forbidden -/
section

/-!
# Avoiding previously selected exit targets

At level one the host degree is at most 10^9. The available slack
therefore allows us to forbid every neighbor of every used target.
All the target lists of a surviving vertex remain intact.
-/

namespace Chvatal.V49.Supply

open Quant Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {S : Set V}
    {U Y : Fin 15 → Set V} {h : ℕ}

theorem forbidden (hd : ∀ v, (F.neighborSet v).ncard ≤ f₀)
    (hl : ∀ v ∈ S, ∀ j, 40 ≤ (F.neighborSet v ∩ U j).ncard)
    (hy : ∀ j, (Y j).ncard ≤ 6*h) :
    ∃ X : Set V, X.ncard ≤ (10^18)*h ∧
      ∀ v ∈ S \ X, ∀ j, 3 ≤ (F.neighborSet v ∩ (U j \ Y j)).ncard := by
  let T := ⋃ j, Y j
  let X := ⋃ y : T, F.neighborSet y
  have ht : T.ncard ≤ 15*(6*h) := by
    refine (Set.ncard_iUnion_le_of_fintype Y).trans ?_
    have he := sum_le_sum (s := univ) (fun j _ ↦ hy j)
    simpa [sum_const] using he
  refine ⟨X,?_,?_⟩
  · refine (Set.ncard_iUnion_le_of_fintype (fun y : T ↦ F.neighborSet y)).trans ?_
    have he := sum_le_sum (s := univ) (fun y : T ↦ fun _ ↦ hd y)
    rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq] at he
    refine he.trans ((Nat.mul_le_mul_right _ ht).trans ?_)
    unfold f₀
    omega
  · intro v hv j
    have hu : F.neighborSet v ∩ U j ⊆ F.neighborSet v ∩ (U j \ Y j) := by
      rintro y ⟨hvy,hy⟩
      refine ⟨hvy,hy,fun hmem ↦ hv.2 ?_⟩
      exact Set.mem_iUnion.mpr ⟨⟨y,Set.mem_iUnion.mpr ⟨j,hmem⟩⟩,
        (show F.Adj v y from hvy).symm⟩
    exact (show 3 ≤ 40 by decide).trans ((hl _ hv.1 j).trans (Set.ncard_le_ncard hu))

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Transversal -/
section

/-!
# Choosing compatible options for every tree

Use the exchange lemma with the number of unrepresented owners in
place of the component count. Deleting n conflicts can rule out at
most n owners, since those conflicts have at most 2n endpoints.
-/

namespace Chvatal.V49.Supply

open Finset Conflict
open scoped Classical

variable {I A : Type*} [Fintype I]

private noncomputable def missing (owner : A → I) : Count A where
  c S := (univ \ S.image owner).card
  mono := by
    intro S T h
    apply card_le_card
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hi' ↦ (mem_sdiff.mp hi).2 (image_mono owner h hi')⟩
  one := by
    intro S a
    apply le_trans _ (card_insert_le (owner a) _)
    apply card_le_card
    intro i hi
    by_cases h : i = owner a
    · exact mem_insert.mpr (.inl h)
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,?_⟩)
    rw [image_insert]
    exact fun h' ↦ (mem_sdiff.mp hi).2 ((mem_insert.mp h').resolve_left h)
  span := by
    intro S T h he F
    have eq : S.image owner = T.image owner := by
      apply eq_of_subset_of_card_le (image_mono owner h)
      have := card_sdiff_add_card_eq_card (subset_univ (S.image owner))
      have := card_sdiff_add_card_eq_card (subset_univ (T.image owner))
      omega
    rw [image_union,image_union,eq]

theorem transversal [Fintype A] (owner : A → I) (R : A → A → Prop)
    (hr : ∀ a, R a a) (hs : ∀ a b, R a b → R b a)
    (h : ∀ (T : Finset A) (n : ℕ), T.card ≤ 2*n →
      {i | ¬ ∃ a : A, owner a = i ∧ ∀ b ∈ T, ¬ R a b}.ncard ≤ n) :
    ∃ f : I → A, (∀ i, owner (f i) = i) ∧ Pairwise (fun i j ↦ ¬ R (f i) (f j)) := by
  let C : Conflicts A := ⟨fun a b ↦ a ≠ b ∧ R a b,
    fun {_ _} h ↦ ⟨h.1.symm,hs _ _ h.2⟩,fun _ h ↦ h.1 rfl⟩
  let M := missing owner
  have bound (H : Finset (A × A)) : M.c (C.remaining H) ≤ H.card := by
    let T := H.image Prod.fst ∪ H.image Prod.snd
    have ht : T.card ≤ 2*H.card := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    change (univ \ (C.remaining H).image owner).card ≤ H.card
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard ?_) (h T H.card ht)
    intro i hi
    rintro ⟨a,ha,avoid⟩
    refine (mem_sdiff.mp hi).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,ha⟩)
    intro p hp
    have h₁ := avoid p.1 (mem_union_left _ (mem_image_of_mem Prod.fst hp))
    have h₂ := avoid p.2 (mem_union_right _ (mem_image_of_mem Prod.snd hp))
    exact ⟨fun he ↦ h₁ (he ▸ hr a),fun hc ↦ h₁ hc.2,
      fun he ↦ h₂ (he ▸ hr a),fun hc ↦ h₂ hc.2⟩
  have hdel : C.DeletionBound M := fun H _ ↦
    (bound H).trans (Nat.le_add_left _ _)
  have hfull : M.c univ ≤ 0 := (M.mono (subset_univ _)).trans (bound ∅)
  obtain ⟨B,_,free,hb⟩ := Conflict.exists_basis hdel
  have covers (i : I) : ∃ a ∈ B, owner a = i := by
    apply mem_image.mp
    by_contra hn
    have hpos : 0 < M.c B := card_pos.mpr
      (show (univ \ B.image owner).Nonempty from ⟨i,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩)
    exact hpos.not_ge (hb.le.trans hfull)
  choose f hf ho using covers
  refine ⟨f,ho,?_⟩
  intro i j hij hr'
  exact free _ (hf i) _ (hf j) ⟨fun he ↦ hij ((ho i).symm.trans
    ((congrArg owner he).trans (ho j))),hr'⟩

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.LowSelect -/
section

/-!
# Choosing compatible level-one options

The deletions caused by h conflicts can prevent at most Λ times h
leaves from reaching a switch. Since each tree has at least Λ leaves
and different trees have disjoint leaves, at most h trees lose all
their options.
-/

namespace Chvatal.V49.Supply.Low

open Chvatal.Access Quant SimpleGraph Finset
open scoped Classical

universe u

variable {V : Type u} {I : Type*} [Fintype V] [Fintype I] {G K F : SimpleGraph V}
    {D S : Set V} {U : Fin 15 → Set V} {W : I → Rooted G}

omit [Fintype I] in
private lemma budget {h : ℕ} (T : Finset (Offer W S F U)) (ht : T.card ≤ 2*h)
    (hd : ∀ v, (F.neighborSet v).ncard ≤ f₀)
    (hl : ∀ v ∈ S, ∀ j, 40 ≤ (F.neighborSet v ∩ U j).ncard) :
    ∃ (X : Set V) (Z : Fin 15 → Set V), loss * X.ncard ≤ Λ * h ∧
      (∀ a ∈ T, a.used ⊆ X ∧ ∀ j, a.targets j ⊆ Z j) ∧
      ∀ v ∈ S \ X, ∀ j, 3 ≤ (F.neighborSet v ∩ (U j \ Z j)).ncard := by
  let R := ⋃ a : ↥T, a.val.used
  let Z (j) := ⋃ a : ↥T, a.val.targets j
  have hr : R.ncard ≤ 2*h*limit := by
    refine (Set.ncard_iUnion_le_of_fintype (fun a : ↥T ↦ a.val.used)).trans ?_
    have he := sum_le_sum (s := univ) (fun a : ↥T ↦ fun _ ↦ a.val.small)
    rw [sum_const,card_univ,smul_eq_mul,Fintype.card_coe] at he
    exact he.trans (Nat.mul_le_mul_right _ ht)
  have hz (j) : (Z j).ncard ≤ 6*h := by
    refine (Set.ncard_iUnion_le_of_fintype (fun a : ↥T ↦ a.val.targets j)).trans ?_
    have he := sum_le_sum (s := univ) (fun a : ↥T ↦ fun _ ↦ a.val.three j)
    rw [sum_const,card_univ,smul_eq_mul,Fintype.card_coe] at he
    omega
  obtain ⟨B,hb,hm⟩ := forbidden hd hl hz
  refine ⟨R ∪ B,Z,?_,?_,fun v hv ↦ hm v ⟨hv.1,fun h ↦ hv.2 (.inr h)⟩⟩
  · have hh := Set.ncard_union_le R B
    unfold limit at hr
    unfold loss Λ
    omega
  · intro a ha
    exact ⟨fun _ h ↦ .inl (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,h⟩),
      fun _ _ h ↦ Set.mem_iUnion.mpr ⟨⟨a,ha⟩,h⟩⟩

private lemma owners (hsep : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (hsize : ∀ i, Λ ≤ (W i).leaves.ncard) (B : Set I) {L : Set V} {h : ℕ}
    (hl : L.ncard ≤ Λ * h) (hs : ∀ i ∈ B, (W i).leaves ⊆ L) :
    B.ncard ≤ h := by
  let A (i : ↥B) := (W i.val).leaves
  have hdis : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hne
    exact (hsep (fun he ↦ hne (Subtype.ext he))).mono (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
  have hu : (⋃ i, A i) ⊆ L := Set.iUnion_subset fun i ↦ hs i.val i.property
  have hh := (Set.ncard_le_ncard hu).trans hl
  rw [Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hdis,finsum_eq_sum_of_fintype] at hh
  have he := sum_le_sum (s := univ) (fun i : ↥B ↦ fun _ ↦ hsize i.val)
  rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
    mul_comm] at he
  exact Nat.le_of_mul_le_mul_left (he.trans hh) (by decide : 0 < Λ)

theorem select (one : OneSwitch.{u}) (P : Data G K S D (leaves W))
    (hd : ∀ v, (F.neighborSet v).ncard ≤ f₀)
    (hl : ∀ v ∈ S, ∀ j, 40 ≤ (F.neighborSet v ∩ U j).ncard)
    (hav : ∀ i, Disjoint (W i).tree.verts S)
    (hsep : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (hsize : ∀ i, Λ ≤ (W i).leaves.ncard) :
    ∃ a : I → Offer W S F U, (∀ i, (a i).owner = i) ∧
      Pairwise (fun i j ↦ ¬ Offer.clash (a i) (a j)) := by
  apply transversal Offer.owner Offer.clash Offer.self Offer.symmetric
  intro T h ht
  obtain ⟨X,Z,hcost,hsub,hm⟩ := budget T ht hd hl
  obtain ⟨Y,hy,hmin,hpay⟩ := P.retained X
  have hh := (P.missed_bound (hy.trans Set.sdiff_subset) hpay).trans hcost
  refine owners hsep hsize _ hh ?_
  intro i hi x hx
  refine ⟨⟨i,hx⟩,?_⟩
  intro hreach
  obtain ⟨c,hc⟩ := P.provide one hy hmin (Set.disjoint_left.mp (hav i) hx.1) hreach
  obtain ⟨a,ha,haX,haZ⟩ := make_offer hx (hav i) c hc hm
  refine hi ⟨a,ha,?_⟩
  intro b hb hclash
  obtain ⟨hu,hz⟩ := hsub b hb
  rcases hclash with h | ⟨j,h⟩
  · exact h (haX.mono_right hu)
  · exact h ((haZ j).mono_right (hz j))

end Chvatal.V49.Supply.Low

end

/- Chvatal.V49.Supply.Low -/
section

/-!
# Switches and attachment maps at level one

The small-switch theorem is an explicit hypothesis. Each selected
option includes a witness from the root to the switch and a separate
attachment map for each of the fifteen target sets. The disjointness
of the reserved vertices lets us combine the maps for all trees.
-/

namespace Chvatal.V49.Supply

open Chvatal.Access Quant SimpleGraph
open scoped Classical

universe u

variable {V : Type u} {I : Type*} {G K F : SimpleGraph V} {D S : Set V}
    {U : Fin 15 → Set V} {W : I → Rooted G}

private lemma combine {A : I → Set V} {B : Set V} (C : ∀ i, RootedChoice (W i) S ∅)
    (hdis : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (h : ∀ i, ∃ p : (C i).item.switch.exits → V, Function.Injective p ∧
      ∀ x, F.Adj x.val (p x) ∧ p x ∈ B ∧ p x ∈ A i) :
    ∃ p : exits C → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ B := by
  choose p hi hp using h
  have he (i j : I) (x : (C i).item.switch.exits) (y : (C j).item.switch.exits)
      (hxy : p i x = p j y) : x.val = y.val := by
    by_cases h : i = j
    · subst j
      exact congrArg Subtype.val (hi i hxy)
    exact (Set.disjoint_left.mp (hdis h) (hp i x).2.2 (hxy.symm ▸ (hp j y).2.2)).elim
  have ho (x : exits C) : ∃ i, x.val ∈ (C i).item.switch.exits := x.property
  choose owner howner using ho
  let point (x : exits C) : (C (owner x)).item.switch.exits := ⟨x.val,howner x⟩
  refine ⟨fun x ↦ p (owner x) (point x),?_,?_⟩
  · intro x y hxy
    exact Subtype.ext (he _ _ (point x) (point y) hxy)
  · intro x
    exact ⟨(hp _ (point x)).1,(hp _ (point x)).2.1⟩

theorem low [Fintype V] [Fintype I] (one : Low.OneSwitch.{u})
    (P : Low.Data G K S D (Low.leaves W))
    (hd : ∀ v, (F.neighborSet v).ncard ≤ f₀)
    (hl : ∀ v ∈ S, ∀ j, 40 ≤ (F.neighborSet v ∩ U j).ncard)
    (hav : ∀ i, Disjoint (W i).tree.verts S)
    (hsep : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (hsize : ∀ i, Λ ≤ (W i).leaves.ncard) :
    ∃ C : ∀ i, RootedChoice (W i) S ∅,
      (Pairwise fun i j ↦ Disjoint (C i).item.vertices (C j).item.vertices) ∧
      ∀ j, ∃ p : exits C → V, Function.Injective p ∧
        ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j := by
  obtain ⟨a,ha,hfree⟩ := Low.select one P hd hl hav hsep hsize
  have hw (i) : Low.Witness W S F U i (a i).used (a i).targets := by
    have hh := (a i).witness
    rwa [ha] at hh
  choose C hsub hmatch using hw
  refine ⟨C,?_,?_⟩
  · intro i j hne
    have hd' : Disjoint (a i).used (a j).used := of_not_not fun h ↦ hfree hne (.inl h)
    exact (C i).separate (C j) (hsep hne) (hd'.mono (hsub i) (hsub j))
  · intro j
    refine combine (A := fun i ↦ (a i).targets j) C ?_ (fun i ↦ hmatch i j)
    exact fun _ _ hne ↦ of_not_not fun h ↦ hfree hne (.inr ⟨j,h⟩)

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.InstanceLow -/
section

/-!
# The minus reserve and level-one leaves

A first-level vertex cannot have a full list of earlier neighbours.
It therefore lies in a patch, all of whose vertices have level one.
The colour assignment already confines the entire minus reserve to
that level. The leaf bound uses the count for the larger class W'.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph ShortTrees Supply
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

lemma patch_closed {D : Finset V} (hd : D ∈ P.reserves.host.levels.patches)
    (v : V) (hv : v ∈ D) : P.reserves.host.patches.neighborSet v ⊆ (↑D : Set V) := by
  intro w hw
  have hh : w ∈ offers P.reserves.host.patches univ v :=
    mem_filter.mpr ⟨mem_univ _,hw⟩
  rw [P.reserves.host.stages.merged.internal D hd v hv] at hh
  exact (mem_filter.mp hh).1

lemma patch_neighbours (v : V) :
    (↑(offers P.reserves.host.patches univ v) : Set V) =
      P.reserves.host.patches.neighborSet v := by
  ext w
  exact ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma neg_level {v : V} (hv : v ∈ P.classes .neg) : P.reserves.host.levels.level v = 1 := by
  have hh := (mem_filter.mp (P.draw.permitted .neg hv)).2
  simpa [Colour.allowed,Incidence.firstLevel] using hh

lemma first_patch {v : V} (hv : P.reserves.host.levels.level v = 1) :
    ∃ D ∈ P.reserves.host.levels.patches, v ∈ D ∧ D.card ≤ height 1 := by
  have h := P.reserves.host.stages.valid
  rcases h.covered v (hv.trans_le (level_spec _).1) with he|⟨D,hd,hm⟩
  · obtain ⟨w,hw⟩ := card_pos.mp ((by decide : 0 < b).trans_eq he.symm)
    exact ((h.bounds w).1.not_gt ((h.list_adj v w hw).2.trans_eq hv)).elim
  · obtain ⟨j,_,hs,hl⟩ := (h.patches_ok D hd).2
    exact ⟨D,hd,hm,((hl v hm).symm.trans hv) ▸ hs⟩

private lemma first_counts {v : V} (hv : P.reserves.host.levels.level v = 1) :
    let N := P.reserves.host.patches.neighborSet v
    236 * b ≤ 1000 * (N ∩ (↑(P.classes .neg) : Set V)).ncard ∧
    1000 * (N ∩ (↑(P.classes .neg) : Set V)).ncard ≤ 331 * f ∧
    1000 * (N ∩ (↑(P.classes .W') : Set V)).ncard ≤
      934 * (N ∩ (↑(P.classes .neg) : Set V)).ncard := by
  obtain ⟨D,hd,hm,_⟩ := P.first_patch hv
  obtain ⟨hl,hu,hf⟩ := ((P.plan.host_conclusions P.draw).2.2 D hd v hm).2 hv
  have h := P.reserves.host.stages.merged
  dsimp only
  rw [← P.patch_neighbours,← coe_inter,← coe_inter,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact ⟨(Nat.mul_le_mul_left _ (h.minDegree D hd v hm)).trans hl,
    hu.trans (Nat.mul_le_mul_left _ (h.maxDegree v)),hf⟩

theorem low_data {L : Set V} (hw : L ⊆ (↑(P.classes .W') : Set V))
    (hl : ∀ v ∈ L, P.reserves.host.levels.level v = 1) :
    Low.Data G P.reserves.host.patches (↑(P.classes .neg)) (↑(P.classes .neg)) L := by
  refine ⟨P.reserves.host.stages.merged.sub,Set.Subset.rfl,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨D,hd,hm,hs⟩ := P.first_patch (P.neg_level hv)
    exact ⟨↑D,hm,by rwa [Set.ncard_coe_finset],P.patch_closed hd⟩
  · intro v hv
    exact (P.first_counts (hv.elim P.neg_level (hl v))).1
  · intro v hv
    exact (P.first_counts (P.neg_level hv)).2.1
  · intro v hv
    exact le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ hw))) (P.first_counts (P.neg_level hv)).2.2

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Supply.PatchBase -/
section

/-!
# Avoiding a forbidden set in a patch

We maximize a degree score on the available vertices. Comparing this
score with the score on the full available set bounds the sum of
degrees into S at the discarded vertices. The relative degree
hypothesis then bounds the incidences from unsuccessful starts.
-/

namespace Chvatal.V49.Supply

open Access MakeSwitch Quant SimpleGraph Finset
open scoped Classical

def load (i : ℕ) := 10^27 * Switch.budget i

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}

lemma patch_remaining (lo : ∀ x, b ≤ (G.neighborSet x).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ f)
    (hs : ∀ x, 6 * (G.neighborSet x).ncard ≤ 100 * (G.neighborSet x ∩ S).ncard)
    (W : Set V) :
    ∃ Y ⊆ S \ W, (∀ x ∈ Y, 10^10 ≤ (G.neighborSet x ∩ Y).ncard) ∧
      (unreachable G Y).ncard ≤ 10^25 * W.ncard := by
  have lower (x) : 4*10^10 ≤ 1 * (G.neighborSet x ∩ S).ncard := by
    have := lo x
    unfold b at this
    linarith only [this,hs x]
  obtain ⟨Y,hy,hbest⟩ := exists_best G 1 (4 * 10^10) (S \ W)
  refine ⟨Y,hy,fun x hx ↦ ?_,?_⟩
  · have := hbest.degree hy x hx
    omega
  let Z := (S \ W) \ Y
  let A := S ∩ W
  have ha : S \ A = S \ W := by ext; simp [A]
  have hsplit : S \ Y = A ∪ Z := by
    ext x
    have := @hy x
    simp only [A,Z,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at *
    tauto
  have hdis : Disjoint A Z := Set.disjoint_left.mpr fun _ hx hz ↦ hz.1.2 hx.2
  have hc : volume G Z + 2 * arcs G Z Y ≤ 2 * 10^10 * Z.ncard := by
    have h := hbest (S \ W) Set.Subset.rfl
    rw [volume_split G hy,arcs_symm G Y,← Set.ncard_sdiff_add_ncard_of_subset hy] at h
    unfold Z
    linarith only [h]
  have hz : arcs G Z S ≤ 2 * (f * A.ncard) := by
    have hh : arcs G Z S = arcs G Z A + (arcs G Z Y + volume G Z) := by
      rw [arcs_split G Z (show A ⊆ S from Set.inter_subset_left),ha,arcs_split G Z hy]
      rfl
    linarith only [hh,hc,arcs_le hi Z A,arcs_lower lower Z,Nat.zero_le (arcs G Z Y)]
  let X := unreachable G Y
  have he : arcs G X Y = 0 := by
    apply sum_eq_zero
    intro x hx
    have h : x ∈ unreachable G Y := Set.mem_toFinset.mp hx
    rw [Set.eq_empty_of_forall_notMem
      (show ∀ z, z ∉ G.neighborSet x ∩ Y from fun z hz ↦ h ⟨z,hz.2,hz.1⟩),Set.ncard_empty]
  have he' : arcs G X Z ≤ 17 * arcs G Z S := by
    rw [arcs_symm]
    unfold arcs
    rw [mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    have h : (G.neighborSet z ∩ X).ncard ≤ (G.neighborSet z).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left
    linarith only [h,hs z,Nat.zero_le (G.neighborSet z ∩ S).ncard]
  have hx := arcs_lower lower X
  rw [arcs_split G X (hy.trans Set.sdiff_subset),he,zero_add,hsplit,arcs_symm,
    arcs_union G hdis,arcs_symm G A,arcs_symm G Z] at hx
  have hu := arcs_le hi X A
  have hw : A.ncard ≤ W.ncard := Set.ncard_le_ncard Set.inter_subset_right
  unfold f at hu hz
  change X.ncard ≤ 10^25 * W.ncard
  linarith only [hx,hz,he',hu,hw,Nat.zero_le W.ncard]

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Routes -/
section

/-!
# Bounding the number of competitors of a higher-level leaf

Start with patch choices on the first reserve. Follow parent edges
down to the first such choice, then continue with the chosen access.
The parents contribute at most one vertex per level to any route.
For the reverse count they increase the bound by at most d+1 per level.
-/

namespace Chvatal.V49.Supply

open Access SimpleGraph
open scoped Classical

variable {V : Type*}

structure Starts (G : SimpleGraph V) (S : Set V) (rank : V → ℕ) (A : Set V) where
  choice : ∀ x : A, PatchChoice G S (Switch.budget (rank x)) x.val
  level : ∀ x, ∀ z ∈ (choice x).support, rank z = rank x
  cap : ∀ z, {x | z ∈ (choice x).support}.ncard ≤ load (rank z)

lemma budget_mono : Monotone Switch.budget := by
  intro i j h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 h))

lemma usage_mono : Monotone load :=
  fun _ _ h ↦ Nat.mul_le_mul_left _ (budget_mono h)

end Chvatal.V49.Supply

namespace Chvatal.V49.Supply

open Access SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {rank : V → ℕ} {S T A : Set V}
    {d l : ℕ} {x y : V}

def Starts.targets (F : Starts G S rank A) (z : V) :=
  insert z (Subtype.val '' {x | z ∈ (F.choice x).support})

lemma Starts.targets_bound [Finite V] (F : Starts G S rank A) (z : V) :
    (F.targets z).ncard ≤ load (rank z) + 1 := by
  refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Set.ncard_image_le (Set.toFinite _)).trans (F.cap z)

def throughLevel (rank : V → ℕ) (i : ℕ) : Set V := {z | rank z ≤ i}

structure Route (F : Starts G S rank A) (P : Parents G rank l S T A d) (x : V) where
  item : AccessedSwitch G x
  inside : item.switch.vertices ⊆ S
  rest : item.vertices \ {x} ⊆ S ∪ T
  below : item.vertices ⊆ throughLevel rank (rank x)
  thin : Set.InjOn rank (item.vertices \ S)
  small : ∀ i, (item.vertices ∩ S ∩ throughLevel rank i).ncard ≤ Switch.budget i
  trace : ∀ z ∈ item.vertices, x ∈ P.back (rank x) (F.targets z)

namespace Route

variable {F : Starts G S rank A} {P : Parents G rank l S T A d}

lemma at_patch [Finite V] (F : Starts G S rank A) (P : Parents G rank l S T A d)
    (hx : x ∉ S) (ha : x ∈ A) :
    Nonempty (Route F P x) := by
  let a : A := ⟨x, ha⟩
  let c := F.choice a
  have uniq (z) (hz : z ∈ c.item.vertices \ S) : z = x := by
    by_contra hn
    exact hz.2 (c.subset ⟨hz.1, hn⟩)
  refine ⟨⟨c.item, c.inside, (fun _ hz ↦ .inl (c.subset hz)), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    by_cases h : z = x
    · exact h.symm ▸ (show x ∈ throughLevel rank (rank x) from Nat.le_refl (rank x))
    exact (F.level a z ⟨hz, h⟩).le
  · exact fun z hz w hw _ ↦ (uniq z hz).trans (uniq w hw).symm
  · intro i
    have hs : c.item.vertices ∩ S ∩ throughLevel rank i ⊆ c.support :=
      fun z hz ↦ ⟨hz.1.1, fun h ↦ hx ((show z = x from h) ▸ hz.1.2)⟩
    rcases (c.item.vertices ∩ S ∩ throughLevel rank i).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · change (c.item.vertices ∩ S ∩ throughLevel rank i).ncard ≤ _
      rw [h, Set.ncard_empty]; exact Nat.zero_le _
    have hl : rank a ≤ i := (F.level a z (hs hz)).symm.le.trans hz.2
    exact (Set.ncard_le_ncard hs).trans (c.small.trans (budget_mono hl))
  · intro z hz
    apply P.start
    by_cases he : z = x
    · exact .inl he.symm
    exact .inr ⟨a, ⟨hz, he⟩, rfl⟩

lemma extend [Finite V] (U : Route F P y)
    (hx : x ∉ S) (hy : y ∈ T) (lt : rank y < rank x)
    (child : P.edge x y) (e : G.Adj x y) :
    Nonempty (Route F P x) := by
  have fresh : x ∉ U.item.vertices := fun h ↦ lt.not_ge (U.below h)
  have hd (z) (hz : z ∈ e.toWalk.support) (ht : z ∈ U.item.vertices) : z = y := by
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hz
    exact hz.resolve_left (fun h ↦ fresh (h ▸ ht))
  let C := U.item.prepend e.toWalk e.isPath_toWalk hd
  have he : C.vertices = insert x U.item.vertices := by
    unfold C
    rw [AccessedSwitch.prepend_vertices]
    ext z
    rw [Set.mem_union, Set.mem_ofPred_eq, Adj.support_toWalk, List.mem_cons,
      List.mem_singleton, Set.mem_insert_iff]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (h.symm ▸ U.item.start_mem)
      · exact .inr h
    · exact fun h ↦ h.imp_left Or.inl
  refine ⟨⟨C, U.inside, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [he]
    rintro z ⟨hz, hn⟩
    by_cases h : z = y
    · exact .inr (h.symm ▸ hy)
    exact U.rest ⟨(Set.mem_insert_iff.mp hz).resolve_left hn, h⟩
  · rw [he]
    rintro z (rfl | hz)
    · exact Nat.le_refl (rank z)
    · exact le_trans (U.below hz) lt.le
  · rw [he]
    rintro z ⟨rfl | hz, hn⟩ w ⟨rfl | hw, hm⟩ eq
    · rfl
    · exact (lt.not_ge (eq.symm ▸ U.below hw)).elim
    · exact (lt.not_ge (eq ▸ U.below hz)).elim
    · exact U.thin ⟨hz, hn⟩ ⟨hw, hm⟩ eq
  · intro i
    rw [he]
    refine le_trans (Set.ncard_le_ncard ?_) (U.small i)
    rintro z ⟨⟨hz, hs⟩, hl⟩
    exact ⟨⟨(Set.mem_insert_iff.mp hz).resolve_left (fun h ↦ hx (h ▸ hs)), hs⟩, hl⟩
  · rw [he]
    rintro z (rfl | hz)
    · exact P.start (Set.mem_insert _ _)
    · exact P.advance child lt (U.trace z hz)

theorem exists_route [Finite V] (F : Starts G S rank A) (P : Parents G rank l S T A d)
     (st : Disjoint S T)
    (x : V) (hx : x ∉ S) (hl : rank x < l) : Nonempty (Route F P x) := by
  by_cases ha : x ∈ A
  · exact at_patch F P hx ha
  obtain ⟨y, hp, e, hy, lt⟩ := P.step x ⟨hl, hx, ha⟩
  obtain ⟨U⟩ := exists_route F P st y (Set.disjoint_right.mp st hy) (lt.trans hl)
  exact U.extend hx hy lt hp e
termination_by rank x

def support (U : Route F P x) := U.item.vertices \ {x}

lemma support_low [Finite V] (U : Route F P x) (i : ℕ) :
    (U.support ∩ throughLevel rank i).ncard ≤ i + 1 + Switch.budget i := by
  let Y := (U.item.vertices \ S) ∩ throughLevel rank i
  have he : Y.ncard ≤ i + 1 := by
    have hi : Set.InjOn rank Y := U.thin.mono Set.inter_subset_left
    have hs : rank '' Y ⊆ (↑(Finset.range (i+1)) : Set ℕ) := by
      rintro j ⟨z, hz, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hz.2)
    rw [← hi.ncard_image]
    exact (Set.ncard_le_ncard hs).trans_eq (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hs : U.support ∩ throughLevel rank i ⊆ Y ∪ U.item.vertices ∩ S ∩ throughLevel rank i := by
    rintro z ⟨hz, hl⟩
    by_cases h : z ∈ S
    · exact .inr ⟨⟨hz.1, h⟩, hl⟩
    · exact .inl ⟨⟨hz.1, h⟩, hl⟩
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add he (U.small i)))

end Route

end Chvatal.V49.Supply

namespace Chvatal.V49.Supply

open Access SimpleGraph Levels

variable {V I J A : Type*} {G F : SimpleGraph V} {rank : V → ℕ} {S T E : Set V}
    {d k l : ℕ} {U : J → Set V} {lev : I → ℕ}
    {D : I → Set A} {r : ℕ → ℝ}

def useBound (d : ℕ) (i : ℕ) :=
  (load i + 1) * (d+1)^i

def conflictBound (d k m : ℕ) (i : ℕ) :=
  (i + 1 + Switch.budget i) * useBound d i +
    m * (9 * (3 * k * useBound d i))

variable {M : Starts G S rank E} {P : Parents G rank l S T E d} {a : A → V}
    (R : ∀ x, Route M P (a x)) (B : ExitLists F S U k)

def conflict (x y : A) : Prop :=
  (∃ z ∈ (R x).support, z ∈ (R y).support) ∨ ∃ j, ∃ z ∈ B.touched (R x).item.switch j,
    z ∈ B.touched (R y).item.switch j

lemma conflict_symm : ∀ x y, conflict R B x y → conflict R B y x := by
  rintro x y (⟨z, hx, hy⟩ | ⟨j, z, hx, hy⟩)
  · exact .inl ⟨z, hy, hx⟩
  · exact .inr ⟨j, z, hy, hx⟩

variable [Finite V] [Finite A] {i : ℕ}

omit [Finite A] in
lemma route_count (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b) (i : ℕ) (z : V) :
    {x | x ∈ pool D lev i ∧ z ∈ (R x).item.vertices}.ncard ≤ useBound d i := by
  let L := {x | x ∈ pool D lev i ∧ z ∈ (R x).item.vertices}
  change L.ncard ≤ useBound d i
  have trace (x) (hx : x ∈ L) :
      a x ∈ P.back i (M.targets z) ∧ rank z ≤ i := by
    obtain ⟨b, hb, h⟩ := hx.1
    have he := (level b x h).trans hb
    exact ⟨P.mono he.le ((R x).trace z hx.2), le_trans ((R x).below hx.2) he.le⟩
  rcases L.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  have hn := (M.targets_bound z).trans (Nat.succ_le_succ (usage_mono (trace x hx).2))
  exact (Set.ncard_le_ncard_of_injOn a (fun x hx ↦ (trace x hx).1) inj.injOn).trans
    ((P.bound i (M.targets z)).trans (Nat.mul_le_mul_right _ hn))

lemma touching_count (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b) (i : ℕ) (j : J) (z : V) :
    {x | x ∈ pool D lev i ∧ z ∈ B.touched (R x).item.switch j}.ncard ≤
      3 * k * useBound d i := by
  have hc := cover {v | z ∈ B.entries j v}
    (fun v ↦ {x | x ∈ pool D lev i ∧ v ∈ (R x).item.vertices})
    (B.count j z) (fun v _ ↦ route_count R inj level i v)
  refine le_trans (Set.ncard_le_ncard ?_) hc
  rintro x ⟨hx, v, hv, hz⟩
  exact ⟨v, hz, hx, .inl ((R x).item.switch.exits_subset hv)⟩

lemma conflict_count [Fintype J] (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b) (i : ℕ) (x : A) :
    (related D lev (conflict R B) i x).ncard ≤ conflictBound d k (Fintype.card J) i := by
  let W := (R x).item.switch
  let L (j : J) := {y | ∃ z ∈ B.touched W j, y ∈ pool D lev i ∧
    z ∈ B.touched (R y).item.switch j}
  have hL (j) : (L j).ncard ≤ 9 * (3 * k * useBound d i) :=
    cover _ (fun z ↦ {y | y ∈ pool D lev i ∧ z ∈ B.touched (R y).item.switch j})
      (B.touched_size W (R x).inside j) (fun z _ ↦ touching_count R B inj level i j z)
  have he := cover Set.univ L (n := Fintype.card J) (by simp) (fun j _ ↦ hL j)
  have hv := cover ((R x).support ∩ throughLevel rank i)
    (fun z ↦ {y | y ∈ pool D lev i ∧ z ∈ (R y).item.vertices})
    ((R x).support_low i) (fun z _ ↦ route_count R inj level i z)
  refine le_trans (Set.ncard_le_ncard ?_) ((Set.ncard_union_le _ _).trans (Nat.add_le_add hv he))
  rintro y ⟨hy, ⟨z, hx, hz⟩ | ⟨j, z, hx, hz⟩⟩
  · obtain ⟨b, hb, hm⟩ := hy
    have hl : rank z ≤ i := le_trans ((R y).below hz.1) ((level b y hm).trans hb).le
    exact .inl ⟨z, ⟨hx, hl⟩, ⟨b, hb, hm⟩, hz.1⟩
  · exact .inr ⟨j, Set.mem_univ _, z, hx, hy, hz⟩

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Network -/
section

/-!
# Disjoint patches at their assigned levels

A choice in a patch only uses vertices of the patch. Since different
patches have disjoint vertex sets, the bound for a single patch also
bounds the number of choices through a given vertex in the host.
-/

namespace Chvatal.V49.Supply

open Access SimpleGraph
open scoped Classical

variable {V J : Type*} {G : SimpleGraph V} {S : Set V} {rank : V → ℕ}

structure Patches (G : SimpleGraph V) (S : Set V) (rank : V → ℕ) (J : Type*) where
  vertices : J → Set V
  graph : ∀ j, SimpleGraph (vertices j)
  edges : ∀ j (x y : vertices j), (graph j).Adj x y → G.Adj x.val y.val
  separate : Pairwise fun i j ↦ Disjoint (vertices i) (vertices j)
  grade : J → ℕ
  level : ∀ j, ∀ x ∈ vertices j, rank x = grade j
  order : ∀ j, (vertices j).ncard ≤ Quant.height (grade j + 1)
  lower : ∀ j (x : vertices j), Quant.b ≤ ((graph j).neighborSet x).ncard
  upper : ∀ j (x : vertices j), ((graph j).neighborSet x).ncard ≤ Quant.f
  reserve_degree : ∀ j (x : vertices j), 6 * ((graph j).neighborSet x).ncard ≤
    100 * ((graph j).neighborSet x ∩ {y | y.val ∈ S}).ncard

namespace Patches

variable (P : Patches G S rank J)

def starts : Set V := {x | x ∉ S ∧ ∃ j, x ∈ P.vertices j}

def reserve (j : J) : Set (P.vertices j) := {y | y.val ∈ S}

noncomputable def index (x : P.starts) : J := Classical.choose x.property.2

lemma index_mem (x : P.starts) : x.val ∈ P.vertices (P.index x) :=
  Classical.choose_spec x.property.2

noncomputable def request (x : P.starts) : ↥((P.reserve (P.index x))ᶜ) :=
  ⟨⟨x.val, P.index_mem x⟩, x.property.1⟩

def hom (j : J) : P.graph j →g G := ⟨Subtype.val, fun {x y} h ↦ P.edges j x y h⟩

lemma hom_injective (j : J) : Function.Injective (P.hom j) := Subtype.val_injective

variable [Fintype V]

/-- The selected options for the patch graph itself. -/
abbrev Local (j : J) :=
  ∀ x : ↥((P.reserve j)ᶜ), PatchChoice (P.graph j) (P.reserve j)
    (Switch.budget (P.grade j)) x.val

noncomputable def transfer (T : ∀ j, P.Local j) (x : P.starts) :
    PatchChoice G S (Switch.budget (rank x)) x.val := by
  let j := P.index x
  let c := T j (P.request x)
  let Y := c.item.map (P.hom j) (P.hom_injective j)
  have he : Y.vertices \ {x.val} ⊆ P.hom j '' c.support := by
    unfold Y
    rw [AccessedSwitch.map_vertices]
    rintro z ⟨⟨u, hu, rfl⟩, hn⟩
    exact ⟨u, ⟨hu, fun h ↦ hn (congrArg (P.hom j) h)⟩, rfl⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · rintro z ⟨u, hu, rfl⟩
    exact c.inside hu
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := he hz
    exact c.subset hu
  · have hb : Switch.budget (P.grade j) ≤ Switch.budget (rank x) := by
      rw [P.level _ _ (P.index_mem x)]
    exact (Set.ncard_le_ncard he).trans ((Set.ncard_image_le (Set.toFinite _)).trans
      (c.small.trans hb))

lemma transfer_mem (T : ∀ j, P.Local j) (x : P.starts) {z : V}
    (hz : z ∈ (P.transfer T x).support) :
    ∃ u ∈ (T (P.index x) (P.request x)).support, u.val = z := by
  have he : z ∈ ((T (P.index x) (P.request x)).item.map (P.hom (P.index x))
      (P.hom_injective _)).vertices := hz.1
  rw [AccessedSwitch.map_vertices] at he
  obtain ⟨u, hu, rfl⟩ := he
  exact ⟨u, ⟨hu, fun h ↦ hz.2 (congrArg (P.hom _) h)⟩, rfl⟩

theorem combine (T : ∀ j, P.Local j)
    (hT : ∀ j w, {x | w ∈ (T j x).support}.ncard ≤ load (P.grade j)) :
    Nonempty (Starts G S rank P.starts) := by
  refine ⟨⟨P.transfer T, ?_, ?_⟩⟩
  · intro x z hz
    obtain ⟨u, _, rfl⟩ := P.transfer_mem T x hz
    exact (P.level _ _ u.property).trans (P.level _ _ (P.index_mem x)).symm
  intro z
  let U := {x | z ∈ (P.transfer T x).support}
  change U.ncard ≤ load (rank z)
  rcases U.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨w, _, hw⟩ := P.transfer_mem T a ha
  let j := P.index a
  have hz : z ∈ P.vertices j := hw ▸ w.property
  have hb : load (P.grade j) ≤ load (rank z) := by rw [P.level _ _ hz]
  let L := {y | w ∈ (T j y).support}
  have hs : Subtype.val '' U ⊆ (fun y : ↥((P.reserve j)ᶜ) ↦ y.val.val) '' L := by
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨u, hu, he⟩ := P.transfer_mem T x hx
    have hij : P.index x = j := by
      by_contra hn
      exact Set.disjoint_left.mp (P.separate hn) (he ▸ u.property) hz
    change ∃ y : ↥((P.reserve j)ᶜ), w ∈ (T j y).support ∧ y.val.val = x.val
    subst z
    have aux (i) (y : ↥((P.reserve i)ᶜ)) (v : P.vertices i) (h : v ∈ (T i y).support)
        (eq : v.val = w.val) (eq' : i = j) :
        ∃ y' : ↥((P.reserve j)ᶜ), w ∈ (T j y').support ∧ y'.val.val = y.val.val := by
      subst i
      exact ⟨y, Subtype.ext eq ▸ h, rfl⟩
    exact aux _ _ _ hu he hij
  rw [← Set.ncard_image_of_injective U Subtype.val_injective]
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Set.toFinite _)).trans
    ((hT j w).trans hb))

end Patches

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Budget -/
section

/-!
# The cost of the possible competitors

The first level has index zero. Each increase of the level multiplies
both the length and the patch load by a million. Reversing the parent
edges costs at most another factor of ten to the twenty-fourth.
-/

namespace Chvatal.V49.Supply

def copies : ℕ := 5 * 10^22
def slots : ℕ := 5 * 10^7

lemma scale_eq (i : ℕ) : Switch.budget i = 227 * 10^18 * 10^(6*i) := by
  unfold Switch.budget
  rw [show 6*i = 2*(3*i) by omega,pow_mul (10:ℕ) 2]
  rfl

lemma conflicts (i : ℕ) : conflictBound copies slots 15 i ≤ 10^(69+36*i) := by
  have ha : 1 ≤ (10:ℕ)^(6*i) := Nat.one_le_pow _ _ (by decide)
  have hi : i < (10:ℕ)^(6*i) := by
    refine lt_of_lt_of_le (Nat.lt_two_pow_self) ?_
    exact le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) i)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : load i + 1 ≤ 10^(48+6*i) := by
    unfold load
    rw [scale_eq,pow_add]
    linarith only [ha]
  have hb : i + 1 + Switch.budget i + 15 * (9 * (3 * slots)) ≤ 10^(21+6*i) := by
    rw [scale_eq,pow_add]
    unfold slots
    linarith only [ha,hi]
  have hp : (copies+1)^i ≤ 10^(24*i) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  unfold conflictBound useBound
  refine le_trans (b := (i + 1 + Switch.budget i + 15 * (9 * (3 * slots))) *
      ((load i + 1) * (copies+1)^i)) (le_of_eq (by ring)) ?_
  refine (Nat.mul_le_mul hb (Nat.mul_le_mul hl hp)).trans ?_
  rw [← pow_add,← pow_add,show 21+6*i+(48+6*i+24*i) = 69+36*i by omega]

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Instance -/
section

/-!
# Patches and descending lists for the plus reserve

The access construction counts from zero. Restricting the merged
patch graph to any of its patches preserves every neighbourhood there.
Outside the patches a full earlier-neighbour list exists at every
assigned level, regardless of the starting vertex's colour.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph ShortTrees Supply
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

def rank (v : V) := P.reserves.host.levels.level v - 1

lemma rank_succ (v : V) : P.rank v + 1 = P.reserves.host.levels.level v :=
  Nat.sub_add_cancel (P.reserves.host.stages.valid.bounds v).1

private def patchLevel (D : ↥P.reserves.host.levels.patches) : ℕ :=
  (P.reserves.host.stages.valid.patches_ok D.val D.property).2.choose

private lemma patch_spec (D : ↥P.reserves.host.levels.patches) :
    D.val.card ≤ height (P.patchLevel D) ∧
    ∀ v ∈ D.val, P.reserves.host.levels.level v = P.patchLevel D :=
  (P.reserves.host.stages.valid.patches_ok D.val D.property).2.choose_spec.2

private lemma local_size (D : ↥P.reserves.host.levels.patches) (v : (↑D.val : Set V)) :
    ((P.reserves.host.patches.induce (↑D.val : Set V)).neighborSet v).ncard =
      (offers P.reserves.host.patches univ v.val).card := by
  rw [Access.induced_degree,Set.inter_eq_self_of_subset_left (P.patch_closed D.property _ v.property),
    ← P.patch_neighbours,Set.ncard_coe_finset]

private lemma local_pos (D : ↥P.reserves.host.levels.patches) (v : (↑D.val : Set V)) :
    ((P.reserves.host.patches.induce (↑D.val : Set V)).neighborSet v ∩
      {w | w.val ∈ (↑(P.classes .pos) : Set V)}).ncard =
      (offers P.reserves.host.patches univ v.val ∩ P.classes .pos).card := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,← Set.ncard_coe_finset,
    coe_inter,P.patch_neighbours]
  congr 1
  ext w
  exact ⟨by rintro ⟨z,h,rfl⟩; exact ⟨h.1,h.2⟩,
    fun h ↦ ⟨⟨w,P.patch_closed D.property _ v.property h.1⟩,⟨h.1,h.2⟩,rfl⟩⟩

def supplyPatches :
    Patches G (↑(P.classes .pos)) P.rank ↥P.reserves.host.levels.patches where
  vertices D := ↑D.val
  graph D := P.reserves.host.patches.induce (↑D.val : Set V)
  edges _ _ _ h := P.reserves.host.stages.merged.sub h
  separate := by
    intro D E hn
    exact Set.disjoint_left.mpr fun _ hd he ↦ disjoint_left.mp
      (P.reserves.host.stages.valid.disjoint D.property E.property (mt Subtype.ext hn)) hd he
  grade D := P.patchLevel D - 1
  level D v hv := congrArg (· - 1) ((P.patch_spec D).2 v hv)
  order D := by
    obtain ⟨v,hv⟩ := (P.reserves.host.stages.valid.patches_ok D.val D.property).1.1
    have hh := (P.reserves.host.stages.valid.bounds v).1.trans_eq ((P.patch_spec D).2 v hv)
    rw [Set.ncard_coe_finset,Nat.sub_add_cancel hh]
    exact (P.patch_spec D).1
  lower D v := (P.reserves.host.stages.merged.minDegree D.val D.property v.val v.property).trans_eq
    (P.local_size D v).symm
  upper D v := (P.local_size D v).trans_le (P.reserves.host.stages.merged.maxDegree v.val)
  reserve_degree D v := by
    rw [P.local_size D v,P.local_pos D v]
    exact ((P.plan.host_conclusions P.draw).2.2 D.val D.property v.val v.property).1

def supplyLists :
    Access.Lists G P.rank (lastLevel (Nat.card V)) (↑(P.classes .pos))
      (↑(P.classes .S₂)) P.supplyPatches.starts copies f where
  entries v := ↑(P.reserves.host.levels.list v.val ∩ P.classes .S₂)
  valid := by
    intro v w hw
    obtain ⟨hm,ht⟩ := mem_inter.mp hw
    obtain ⟨ha,hl⟩ := P.reserves.host.stages.valid.list_adj v.val w hm
    rw [← P.rank_succ,← P.rank_succ] at hl
    exact ⟨ha,ht,Nat.lt_of_succ_lt_succ hl⟩
  size := by
    intro v
    have hl := v.property.1
    have he := P.reserves.host.stages.valid.covered v.val
      ((P.rank_succ v.val).symm.trans_le (Nat.succ_le_of_lt hl))
    have hb := (P.plan.host_conclusions P.draw).2.1 v.val
      (he.resolve_right (by
        rintro ⟨D,hd,hm⟩
        exact v.property.2.2 ⟨v.property.2.1,⟨D,hd⟩,hm⟩))
    rw [Set.ncard_coe_finset]
    refine le_trans (by decide : f ≤ copies * (b / 10)) (Nat.mul_le_mul_left _ ?_)
    omega
  count := by
    intro w
    have h : (↑(P.reserves.host.levels.users w) : Set V).ncard ≤ f := by
      rw [Set.ncard_coe_finset]
      exact P.reserves.host.stages.valid.load w
    refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) h
    intro v hv
    exact (P.reserves.host.levels.mem_users).mpr (mem_inter.mp hv).1

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Supply.Options -/
section

/-!
# Choosing compatible leaves at all higher levels

The level numbered zero is handled separately by the transversal
argument. For the other levels we subtract one before applying the
descending choice theorem. With these shifted indices the original
degree bound has exponent 105 + 36 i. After processing the first
j levels its exponent increases by at most 4 times 100^j.
-/

namespace Chvatal.V49.Supply

open Access.Levels

/-- Number of leaves kept per tree, in the original zero-based indexing. -/
def n (i : ℕ) := 10^(120*100^(i-1))

private def keep (i : ℕ) := 10^(120*100^i)

private def initial (i : ℕ) := 10^(105+36*i)

private lemma diagonal (j : ℕ) : 3 + (105 + 36*j + 4*100^j) ≤ 120*100^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

private lemma growth_factor {j c : ℕ} (hc : c ≤ 10^(105+36*j+4*100^j)) :
    1 + c * keep j ≤ 10^(1+(120*100^j+120*100^j)) := by
  have hw : c ≤ keep j := hc.trans
    (Nat.pow_le_pow_right (by decide) (by have := diagonal j; omega))
  have hp : 0 < keep j * keep j := by unfold keep; positivity
  have hm := Nat.mul_le_mul_right (keep j) hw
  rw [pow_add,pow_add,pow_one]
  change 1 + c * keep j ≤ 10 * (keep j * keep j)
  omega

private lemma width_bound (j i : ℕ) :
    width keep initial j i ≤ 10^(105+36*i+4*100^j) := by
  induction j generalizing i with
  | zero =>
    rw [width]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  | succ j ih =>
    rw [width]
    refine (Nat.mul_le_mul (ih i) (growth_factor (ih j))).trans ?_
    rw [← pow_add,pow_succ (100:ℕ)]
    apply Nat.pow_le_pow_right (by decide)
    have hp : 0 < (100:ℕ)^j := by positivity
    omega

private lemma width_limit (j : ℕ) : 128 * width keep initial j j ≤ keep j := by
  refine (Nat.mul_le_mul (by decide : 128 ≤ 10^3) (width_bound j j)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (diagonal j)

theorem options {I A : Type*} [Fintype I] [Fintype A]
    {D : I → Set A} {lev : I → ℕ} {r : A → A → Prop}
    (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (levels : ∀ b, 1 ≤ lev b)
    (size : ∀ b, n (lev b) ≤ (D b).ncard)
    (symm : ∀ x y, r x y → r y x)
    (cap : ∀ i, 1 ≤ i → ∀ x, (related D lev r i x).ncard ≤ 10^(69+36*i)) :
    ∃ q : I → A, (∀ b, q b ∈ D b) ∧ Pairwise fun i j ↦ ¬ r (q i) (q j) := by
  classical
  choose T hT hn using fun b ↦ Set.exists_subset_card_eq (size b)
  have he : Pairwise fun b c ↦ Disjoint (T b) (T c) :=
    fun b c h ↦ (disj h).mono (hT b) (hT c)
  let level (b : I) := lev b - 1
  let l := Finset.univ.sup level + 1
  have hl (b : I) : level b < l :=
    Nat.lt_succ_of_le (Finset.le_sup (f := level) (Finset.mem_univ _))
  have hc (i) (x : A) : (related T level r i x).ncard ≤ initial i := by
    have hi : initial i = 10^(69+36*(i+1)) := by
      unfold initial
      rw [show 105+36*i = 69+36*(i+1) by omega]
    rw [hi]
    refine le_trans (Set.ncard_le_ncard ?_) (cap (i+1) (by omega) x)
    rintro y ⟨⟨b,hb,hy⟩,e⟩
    exact ⟨⟨b,(Nat.sub_add_cancel (levels b)).symm.trans (congrArg (· + 1) hb),hT b hy⟩,e⟩
  have hp (j : ℕ) : 0 < keep j := by unfold keep; positivity
  obtain ⟨q,hq,pair⟩ := Access.Levels.choose (n := keep) (k := initial)
    symm he hl hn (fun j _ ↦ hp j) (fun j _ ↦ width_limit j) (fun i _ ↦ hc i)
  exact ⟨q,fun b ↦ hT b (hq b),pair⟩

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.High -/
section

/-!
# Disjoint switches and chosen exits for all higher levels

Leaves of level at least two can reach switches in any lower patch.
This construction uses only the plus reserve in every patch, even
a patch at level one. The final choices use the same half of every
target set.
-/

namespace Chvatal.V49.Supply

open Access SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {G F : SimpleGraph V}
    {rank : V → ℕ} {S T E : Set V} {lev : I → ℕ} {l : ℕ} {U : Fin 15 → Set V}

theorem high (W : I → Rooted G)
    (M : Starts G S rank E) (L : Lists G rank l S T E copies Quant.f)
    (st : Disjoint S T) (degree : ∀ v, (F.neighborSet v).ncard ≤ Quant.f₀)
    (many : ∀ v ∈ S, ∀ j, 40 ≤ (F.neighborSet v ∩ U j).ncard)
    (avoid : ∀ b, Disjoint (W b).tree.verts (S ∪ T))
    (disj : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (level : ∀ b, ∀ x ∈ (W b).leaves, rank x = lev b)
    (levels : ∀ b, lev b < l) (high : ∀ b, 1 ≤ lev b)
    (size : ∀ b, n (lev b) ≤ (W b).leaves.ncard) :
    ∃ C : ∀ b, RootedChoice (W b) S T,
      (Pairwise fun i j ↦ Disjoint (C i).item.vertices (C j).item.vertices) ∧
      ∀ j, ∃ p : exits C → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j := by
  obtain ⟨p⟩ := L.parents (by decide)
  have pick (j) (x) (hx : x ∈ S) :
      Quant.f₀ ≤ ((F.neighborSet x ∩ U j).ncard - 2) * slots :=
    le_trans (by decide : Quant.f₀ ≤ (40 - 2) * slots)
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (many x hx j) 2))
  obtain ⟨B⟩ := ExitLists.prepare F S U (by decide : 0 < Quant.f₀) degree pick
  let A := {x | x ∉ S ∧ rank x < l}
  let Y (b : I) := {x : A | x.val ∈ (W b).leaves}
  have ha (b) : (W b).leaves ⊆ A := by
    intro x hx
    exact ⟨fun h ↦ Set.disjoint_left.mp (avoid b) hx.1 (.inl h),
      (level b x hx).trans_lt (levels b)⟩
  have hy (b) : n (lev b) ≤ (Y b).ncard := by
    have hu : Subtype.val '' Y b = (W b).leaves := by
      ext z
      exact ⟨by rintro ⟨x, h, rfl⟩; exact h, fun h ↦ ⟨⟨z, ha b h⟩, h, rfl⟩⟩
    rw [← Set.ncard_image_of_injective (Y b) Subtype.val_injective, hu]
    exact size b
  have hs : Pairwise fun b c ↦ Disjoint (Y b) (Y c) :=
    fun b c h ↦ Set.disjoint_left.mpr fun _ hb hc ↦ Set.disjoint_left.mp (disj h) hb.1 hc.1
  let R (x : A) := Classical.choice (Route.exists_route M p st x x.property.1 x.property.2)
  have hlev : ∀ b, ∀ x ∈ Y b, rank x.val = lev b := fun b x h ↦ level b _ h
  have cap (i : ℕ) (_ : 1 ≤ i) (x : A) :
      (Levels.related Y lev (conflict R B) i x).ncard ≤ 10^(69+36*i) := by
    refine (conflict_count R B Subtype.val_injective hlev i x).trans ?_
    rw [Fintype.card_fin]
    exact conflicts i
  obtain ⟨q,hq,hc⟩ := options hs high hy (conflict_symm R B) cap
  have hdis : Pairwise fun b c ↦ Disjoint (R (q b)).support (R (q c)).support :=
    fun b c h ↦ Set.disjoint_left.mpr fun z hb hc' ↦ hc h (.inl ⟨z,hb,hc'⟩)
  have leaf (b) : (q b).val ∈ (W b).leaves := hq b
  choose branch simple using fun b ↦ (W b).isTree.connected.exists_isPath (W b).root
    ⟨(q b).val, (leaf b).1⟩
  let C (b) : RootedChoice (W b) S T :=
    ⟨(q b).val, leaf b, (R (q b)).item, (R (q b)).inside, (R (q b)).rest,
      branch b, simple b, avoid b⟩
  refine ⟨C,fun b c h ↦ (C b).separate (C c) (disj h) (hdis h),fun j ↦ ?_⟩
  exact B.match_exits (fun b ↦ (R (q b)).item.switch) (fun b ↦ (R (q b)).inside) j
    fun b c h ↦ Set.disjoint_left.mpr fun z hb hc' ↦ hc h (.inr ⟨j,z,hb,hc'⟩)

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.PatchWeights -/
section

/-!
# Comparing one request with an alternative

Give each vertex weight two to the power of its use count. In an
assignment minimizing the total weight, each request costs at most
twice the cost of any alternative at the current weights.
-/

namespace Chvatal.V49.Supply.Charge

open Access Finset
open scoped Classical

noncomputable section

variable {V I : Type*}

def count (A : I → Set V) (x : V) := {i | x ∈ A i}.ncard

def weight (A : I → Set V) (x : V) := (2:ℕ) ^ count A x

variable [Fintype V]

def cost (w : V → ℕ) (U : Set V) := ∑ x, if x ∈ U then w x else 0

lemma cost_bound {w : V → ℕ} {U : Set V} {B r : ℕ}
    (hu : U.ncard ≤ B) (hw : ∀ x ∈ U, w x ≤ r) :
    cost w U ≤ B * r := by
  have he : univ.filter (fun x ↦ x ∈ U) = U.toFinset := by ext; simp
  unfold cost
  rw [← sum_filter,he]
  refine le_trans (sum_le_sum (g := fun _ ↦ r)
    (fun x hx ↦ hw x (Set.mem_toFinset.mp hx))) ?_
  rw [sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card']
  exact Nat.mul_le_mul_right _ hu

variable [Fintype I]

lemma total (A : I → Set V) (w : V → ℕ) :
    ∑ i, cost w (A i) = ∑ x, count A x * w x := by
  unfold cost
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have he : univ.filter (fun i ↦ x ∈ A i) = {i | x ∈ A i}.toFinset := by ext; simp
  rw [← sum_filter,he,sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card']
  rfl

omit [Fintype V] in
private lemma separate (A : I → Set V) (i : I) (x : V) :
    count A x = {j | j ≠ i ∧ x ∈ A j}.ncard + if x ∈ A i then 1 else 0 := by
  unfold count
  by_cases hx : x ∈ A i
  · have he : {j | x ∈ A j} = insert i {j | j ≠ i ∧ x ∈ A j} := by
      ext j
      by_cases hj : j = i <;> simp [hj,hx]
    rw [he,ite_eq_left hx,Set.ncard_insert_of_notMem (by simp)]
  · have he : {j | x ∈ A j} = {j | j ≠ i ∧ x ∈ A j} := by
      ext j
      by_cases hj : j = i <;> simp [hj,hx]
    rw [he,ite_eq_right hx,add_zero]

omit [Fintype V] in
private lemma change_one (A A' : I → Set V) (i : I)
    (same : ∀ j, j ≠ i → A' j = A j) (x : V) :
    2 * weight A' x + (if x ∈ A i then weight A x else 0) ≤
      2 * weight A x + 2 * (if x ∈ A' i then weight A x else 0) := by
  have he : {j | j ≠ i ∧ x ∈ A' j} = {j | j ≠ i ∧ x ∈ A j} := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj,same _ hj]
  unfold weight
  rw [separate A i x,separate A' i x,he]
  by_cases hx : x ∈ A i <;> by_cases hy : x ∈ A' i <;>
    simp only [hx,hy,ite_true,ite_false,add_zero,pow_succ] <;> omega

lemma compare_one (A A' : I → Set V) (i : I) (same : ∀ j, j ≠ i → A' j = A j)
    (hm : ∑ x, weight A x ≤ ∑ x, weight A' x) :
    cost (weight A) (A i) ≤ 2 * cost (weight A) (A' i) := by
  have h := sum_le_sum (s := univ) (fun x _ ↦ change_one A A' i same x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  unfold cost
  omega

variable {D : I → Type*} (P : ∀ i, D i → Set V)

theorem minimum (f₀ : ∀ i, D i) :
    ∃ f : ∀ i, D i, ∀ i c, cost (weight (fun j ↦ P j (f j))) (P i (f i)) ≤
      2 * cost (weight (fun j ↦ P j (f j))) (P i c) := by
  let score (f : ∀ i, D i) := ∑ x, weight (fun j ↦ P j (f j)) x
  have exists_score : ∃ n : ℕ, ∃ f, score f = n := ⟨_,f₀,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec exists_score
  refine ⟨f,fun i c ↦ ?_⟩
  let g := Function.update f i c
  have hs (j) (hj : j ≠ i) : P j (g j) = P j (f j) := by
    unfold g
    rw [Function.update_of_ne hj]
  have hm : score f ≤ score g := hf.trans_le (Nat.find_min' exists_score ⟨g,rfl⟩)
  have he : g i = c := Function.update_self ..
  have h := compare_one _ _ i hs hm
  rw [he] at h
  exact h

end

end Chvatal.V49.Supply.Charge

end

/- Chvatal.V49.Supply.PatchTail -/
section

/-!
# From a weighted mean to an upper bound on every use count

A finite sum of natural numbers is the sum of its upper tail counts.
For powers of two as weights, one use count above twice the target
mean would contribute more than the maximum deficit everywhere else.
-/

namespace Chvatal.V49.Supply.Charge

open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

private lemma tail_sum (f : I → ℕ) {n : ℕ} (h : ∀ i, f i ≤ n) :
    ∑ r ∈ range n, {i | r < f i}.ncard = ∑ i, f i := by
  calc
    _ = ∑ r ∈ range n, ∑ i, if r < f i then 1 else 0 := by
      refine sum_congr rfl fun r _ ↦ ?_
      have he : univ.filter (fun i ↦ r < f i) = {i | r < f i}.toFinset := by ext; simp
      rw [← sum_filter,he,sum_const,smul_eq_mul,mul_one,Set.ncard_eq_toFinset_card']
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have he : (range n).filter (fun r ↦ r < f i) = range (f i) := by
        ext r
        simp only [mem_filter,mem_range]
        exact ⟨And.right,fun hr ↦ ⟨hr.trans_le (h i),hr⟩⟩
      rw [← sum_filter,he,sum_const,smul_eq_mul,mul_one,card_range]

lemma tails {M : ℕ} (f : I → ℕ) (g : V → ℕ)
    (h : ∀ r, {i | r < f i}.ncard ≤ M * {x | r < g x}.ncard) :
    ∑ i, f i ≤ M * ∑ x, g x := by
  let n := (∑ i, f i) + ∑ x, g x
  have hf (i) : f i ≤ n := (single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ i)).trans (Nat.le_add_right _ _)
  have hg (x) : g x ≤ n := (single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ x)).trans (Nat.le_add_left _ _)
  rw [← tail_sum f hf,← tail_sum g hg,mul_sum]
  exact sum_le_sum fun r _ ↦ h r

lemma cap {K : ℕ} (hk : 0 < K) (hn : Fintype.card V < 2 ^ K) (d : V → ℕ)
    (hm : ∑ x, d x * 2 ^ d x ≤ K * ∑ x, 2 ^ d x) (z : V) :
    d z ≤ K + K := by
  by_contra! h
  have hp (x : V) : K * 2 ^ d x + (if x = z then K * 2 ^ (K + K) else 0) ≤
      d x * 2 ^ d x + K * 2 ^ K := by
    by_cases hx : x = z
    · subst x
      rw [ite_eq_left rfl]
      have h₁ := Nat.mul_le_mul_right (2 ^ d z) h.le
      have h₂ := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)
      rw [add_mul] at h₁
      omega
    · rw [ite_eq_right hx,add_zero]
      rcases le_total K (d x) with he | he
      · exact le_add_right (Nat.mul_le_mul_right _ he)
      · exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
  have hs := sum_le_sum (s := univ) (fun x _ ↦ hp x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ] at hs
  simp only [sum_ite_eq',mem_univ,ite_true] at hs
  have hc : K * 2 ^ (K + K) ≤ Fintype.card V * (K * 2 ^ K) := by omega
  rw [pow_add,← mul_assoc,mul_comm (Fintype.card V)] at hc
  exact hn.not_ge (Nat.le_of_mul_le_mul_left hc (by positivity))

end Chvatal.V49.Supply.Charge

end

/- Chvatal.V49.Supply.PatchBalance -/
section

/-!
# Allocating short supports with bounded use

Take a minimum of the exponential potential. If the assigned support
costs more than r, every alternative contains a vertex x with
2 B times its weight greater than r. Thus the obstruction bound
controls the upper tails of all the costs simultaneously.
-/

namespace Chvatal.V49.Supply

open Access Charge
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {D : I → Type*} {M B : ℕ}

theorem allocate (P : ∀ i, D i → Set V) (hM : 0 < M) (hB : 0 < B)
    (small : ∀ i c, (P i c).ncard ≤ B)
    (avoid : ∀ W, (blocked P W).ncard ≤ M * W.ncard)
    (hn : Fintype.card V < 2 ^ (2*M*B)) :
    ∃ f : ∀ i, D i, ∀ z, {i | z ∈ P i (f i)}.ncard ≤ 4*M*B := by
  have he : blocked P ∅ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero (by
    simpa using avoid ∅))
  have hf (i) : ∃ c, Disjoint (P i c) ∅ := by
    by_contra h
    exact Set.notMem_empty i (he ▸ (show i ∈ blocked P ∅ from h))
  choose f₀ _ using hf
  obtain ⟨f,hm⟩ := minimum P f₀
  let A (i) := P i (f i)
  let w := weight A
  have ht (r : ℕ) :
      {i | r < cost w (A i)}.ncard ≤ M * {x | r < 2*B*w x}.ncard := by
    let W := {x | r < 2*B*w x}
    refine le_trans (Set.ncard_le_ncard ?_) (avoid W)
    rintro i hi ⟨c,hc⟩
    have hu (x) (hx : x ∈ P i c) : w x ≤ r / (2*B) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm]
      exact le_of_not_gt (Set.disjoint_left.mp hc hx)
    have hcl := Nat.mul_le_mul_left 2 (cost_bound (small i c) hu)
    rw [← mul_assoc] at hcl
    exact (show r < cost w (A i) from hi).not_ge ((hm i c).trans (hcl.trans (Nat.mul_div_le _ _)))
  have hs := tails (fun i ↦ cost w (A i)) (fun x ↦ 2*B*w x) ht
  rw [total,← Finset.mul_sum,← mul_assoc,show M*(2*B) = 2*M*B by ring] at hs
  refine ⟨f,fun z ↦ ?_⟩
  rw [show 4*M*B = 2*M*B + 2*M*B by ring]
  exact cap (by positivity) hn (Charge.count A) hs z

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Patch -/
section

/-!
# Accesses for every start in a patch

At a fixed level the one-switch result applies to every induced
subgraph retaining minimum degree ten billion. Prepending one edge
from each start and allocating the resulting choices bounds the
number of supports using any fixed vertex.
-/

namespace Chvatal.V49.Supply

open Access Quant SimpleGraph
open scoped Classical

universe u

private lemma patch_height (i : ℕ) :
    height (i+1) < 2 ^ (2*10^25*Switch.budget i) := by
  let q := 672 * 10^7 * 100^i
  have hq : 0 < q := by unfold q; positivity
  have he : 4*q ≤ 2*10^25*Switch.budget i := by
    have hh : (1:ℕ) ≤ 100^i := one_le_pow₀ (by decide)
    have ht : (100:ℕ)^i ≤ (100^i)^3 := le_self_pow₀ hh (by decide)
    unfold q Switch.budget
    rw [mul_comm 3 i,pow_mul]
    linarith only [ht,hh]
  unfold height
  rw [Nat.add_sub_cancel]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_mul 2 4 q]
  exact Nat.pow_lt_pow_left (by decide : 10 < 2^4) hq.ne'

theorem patch {V : Type u} [Fintype V] (G : SimpleGraph V) (S : Set V) (i : ℕ)
    (one : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U) (v : U),
      Fintype.card U ≤ Quant.height (i+1) → (∀ x, 10^10 ≤ (H.neighborSet x).ncard) →
      ∃ A : AccessedSwitch H v, A.vertices.ncard ≤ Switch.budget i)
    (hn : Fintype.card V ≤ Quant.height (i+1))
    (lo : ∀ x, Quant.b ≤ (G.neighborSet x).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ Quant.f)
    (hs : ∀ x, 6 * (G.neighborSet x).ncard ≤ 100 * (G.neighborSet x ∩ S).ncard) :
    ∃ c : ∀ x : ↥(Sᶜ), PatchChoice G S (Switch.budget i) x.val,
      ∀ z, {x | z ∈ (c x).support}.ncard ≤ load i := by
  let P (x : ↥(Sᶜ)) (c : PatchChoice G S (Switch.budget i) x.val) := c.support
  have avoid (W : Set V) : (blocked P W).ncard ≤ 10^25 * W.ncard := by
    obtain ⟨Y,hy,hmin,hbad⟩ := patch_remaining lo hi hs W
    have sub : Subtype.val '' blocked P W ⊆ unreachable G Y := by
      rintro x ⟨z,hz,rfl⟩ ⟨y,hy',e⟩
      have hymin (v : Y) : 10^10 ≤ ((G.induce Y).neighborSet v).ncard := by
        rw [induced_degree]
        exact hmin v v.property
      let g : G.induce Y →g G := (Embedding.induce Y).toHom
      have hg : Function.Injective g := Subtype.val_injective
      obtain ⟨T,ht⟩ := one (G.induce Y) ⟨y,hy'⟩
        ((Fintype.card_le_of_injective _ hg).trans hn) hymin
      apply hz
      refine via_edge (y := g ⟨y,hy'⟩) z.property hy e (T.map g hg) ?_ ?_
      · rw [AccessedSwitch.map_vertices]
        rintro v ⟨w,_,rfl⟩
        exact w.property
      · rw [AccessedSwitch.map_vertices,Set.ncard_image_of_injective _ hg]
        exact ht
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard sub).trans hbad
  have hb : 0 < Switch.budget i := by unfold Switch.budget; positivity
  obtain ⟨c,hc⟩ := allocate P (by decide) hb (fun _ a ↦ a.small) avoid
    (hn.trans_lt (patch_height i))
  refine ⟨c,fun z ↦ (hc z).trans ?_⟩
  exact Nat.mul_le_mul_right _ (by decide : 4*10^25 ≤ 10^27)

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.Merge -/
section

/-!
# Combining the two supplies

The first-level trees and all other trees use disjoint parts of the
switch reserve. Only the latter may use the parent reserve. They also
use disjoint parts of each attachment set, so the two injections give
a single injection on all exits.
-/

namespace Chvatal.V49.Supply

open Access SimpleGraph
open scoped Classical

variable {V I : Type*} {G F : SimpleGraph V} {A B T E : Set V} {W : I → Rooted G}
    {L : Set I} {U Y : Fin 15 → Set V}

lemma combine_maps {X X₀ X₁ A B : Set V}
    (hX : X ⊆ X₀ ∪ X₁) (hab : Disjoint A B)
    (h₀ : ∃ p : X₀ → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ A)
    (h₁ : ∃ p : X₁ → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ B) :
    ∃ p : X → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ A ∪ B := by
  obtain ⟨p,hp,hp'⟩ := h₀
  obtain ⟨q,hq,hq'⟩ := h₁
  let f (x : X) := if h : x.val ∈ X₀ then p ⟨x.val,h⟩ else q ⟨x.val,(hX x.property).resolve_left h⟩
  refine ⟨f,?_,?_⟩
  · intro x y he
    unfold f at he
    split at he <;> split at he
    · exact Subtype.ext (congrArg (fun z : X₀ ↦ z.val) (hp he))
    · rename_i h₀ h₁
      exact (Set.disjoint_left.mp hab (hp' ⟨x.val,h₀⟩).2
        (he.symm ▸ (hq' ⟨y.val,(hX y.property).resolve_left h₁⟩).2)).elim
    · rename_i h₀ h₁
      exact (Set.disjoint_left.mp hab (hp' ⟨y.val,h₁⟩).2
        (he ▸ (hq' ⟨x.val,(hX x.property).resolve_left h₀⟩).2)).elim
    · exact Subtype.ext (congrArg (fun z : X₁ ↦ z.val) (hq he))
  · intro x
    unfold f
    split
    · rename_i h
      exact (hp' ⟨x.val,h⟩).imp_right Or.inl
    · rename_i h
      exact (hq' ⟨x.val,(hX x.property).resolve_left h⟩).imp_right Or.inr

def widen {S R : Set V} {W : Rooted G} (c : RootedChoice W S R)
    (hs : S ⊆ A) (hr : R ⊆ T) (avoid : Disjoint W.tree.verts (A ∪ T)) : RootedChoice W A T :=
  ⟨c.leaf,c.isLeaf,c.tail,c.inside.trans hs,c.rest.trans (Set.union_subset_union hs hr),
    c.branch,c.simple,avoid⟩

theorem merge (D : Reserved G E (Fin 15))
    (C₀ : ∀ i : L, RootedChoice (W i.val) A ∅)
    (C₁ : ∀ i : ↥(Lᶜ), RootedChoice (W i.val) B T)
    (sep₀ : Pairwise fun i j ↦ Disjoint (C₀ i).item.vertices (C₀ j).item.vertices)
    (sep₁ : Pairwise fun i j ↦ Disjoint (C₁ i).item.vertices (C₁ j).item.vertices)
    (att₀ : ∀ j, ∃ p : exits C₀ → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j)
    (att₁ : ∀ j, ∃ p : exits C₁ → V, Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ Y j)
    (parts : ∀ j, D.targets j = U j ∪ Y j) (apart : ∀ j, Disjoint (U j) (Y j))
    (hle : F ≤ G) (hab : Disjoint A (B ∪ T)) (he : Disjoint (A ∪ B) E)
    (avoid : ∀ i, Disjoint (W i).tree.verts ((A ∪ B) ∪ T))
    (disj : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts) :
    Nonempty (Access.Supply W (A ∪ B) T D F) := by
  let C (i : I) := if h : i ∈ L then
      widen (C₀ ⟨i,h⟩) Set.subset_union_left (Set.empty_subset T) (avoid i)
    else widen (C₁ ⟨i,h⟩) Set.subset_union_right Set.Subset.rfl (avoid i)
  have hc₀ (i : I) (h : i ∈ L) :
      (C i).item = (C₀ ⟨i,h⟩).item := by simp only [C,dite_eq_left h]; rfl
  have hc₁ (i : I) (h : i ∉ L) :
      (C i).item = (C₁ ⟨i,h⟩).item := by simp only [C,dite_eq_right h]; rfl
  have cross (i j : I) (hi : i ∈ L) (hj : j ∉ L) :
      Disjoint (C i).item.vertices (C j).item.vertices := by
    refine (C i).separate (C j) (disj (fun e ↦ hj (e ▸ hi))) ?_
    have hi' : C i = widen (C₀ ⟨i,hi⟩) Set.subset_union_left (Set.empty_subset T) (avoid i) :=
      dite_eq_left hi
    have hj' : C j = widen (C₁ ⟨j,hj⟩) Set.subset_union_right Set.Subset.rfl (avoid j) :=
      dite_eq_right hj
    rw [hi',hj']
    have hsub : (C₀ ⟨i,hi⟩).tail.vertices \ {(C₀ ⟨i,hi⟩).leaf} ⊆ A := by
      simpa using (C₀ ⟨i,hi⟩).rest
    exact hab.mono hsub (C₁ ⟨j,hj⟩).rest
  have sep : Pairwise fun i j ↦ Disjoint (C i).item.vertices (C j).item.vertices := by
    intro i j hn
    by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
    · rw [hc₀ i hi,hc₀ j hj]
      exact sep₀ (fun e ↦ hn (congrArg Subtype.val e))
    · exact cross i j hi hj
    · exact (cross j i hj hi).symm
    · rw [hc₁ i hi,hc₁ j hj]
      exact sep₁ (fun e ↦ hn (congrArg Subtype.val e))
  have sub : exits C ⊆ exits C₀ ∪ exits C₁ := by
    rintro z ⟨i,hi⟩
    by_cases h : i ∈ L
    · left
      change z ∈ (C i).item.switch.exits at hi
      rw [hc₀ i h] at hi
      exact ⟨⟨i,h⟩,hi⟩
    · right
      change z ∈ (C i).item.switch.exits at hi
      rw [hc₁ i h] at hi
      exact ⟨⟨i,h⟩,hi⟩
  have inside : exits C ⊆ A ∪ B := by
    rintro z ⟨i,hi⟩
    exact (C i).inside_first ((C i).item.switch.exits_subset hi)
  choose p hp ha using fun j ↦ combine_maps sub (apart j) (att₀ j) (att₁ j)
  let att (j) : Attachment (D.tree j) (exits C) (D.targets j) :=
    ⟨p j,hp j,fun x ↦ hle (ha j x).1,fun x ↦ by rw [parts]; exact (ha j x).2,
      D.allowed j,he.symm.mono (D.contained j) inside⟩
  exact ⟨⟨C,sep,att,fun j x ↦ (ha j x).1⟩⟩

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.All -/
section

/-!
# From all the rooted trees to the switches and paired exits

Use the first part of the target sets for level one, indexed by zero,
and the other part for all later levels. Only the latter group uses
the parent edges. After combining choices, all fifteen trees serve
together in the exit pairing.
-/

namespace Chvatal.V49.Supply

open Access SimpleGraph
open scoped Classical

variable {V I J : Type*} [Fintype V] {G K F : SimpleGraph V} {A B D T E : Set V}
    {U Y : Fin 15 → Set V} {rank : V → ℕ} {l : ℕ}

theorem Patches.prepare (P : Patches G B rank J) : Nonempty (Starts G B rank P.starts) := by
  have hn (j) : Fintype.card (P.vertices j) ≤ Quant.height (P.grade j+1) := by
    rw [Set.fintypeCard_eq_ncard]
    exact P.order j
  choose T hT using fun j ↦ patch (P.graph j) (P.reserve j) (P.grade j)
    (Switch.one (P.grade j)) (hn j) (P.lower j) (P.upper j) (P.reserve_degree j)
  exact P.combine T hT

theorem one_low : Low.OneSwitch := by
  intro V _ G v hn hd
  exact Switch.one 0 G v hn hd

variable [Fintype I]

def first (lev : I → ℕ) := {i | lev i = 0}

theorem all_levels (W : I → Rooted G) (lev : I → ℕ) (R : Reserved G E (Fin 15))
    (p : Low.Data G K A D (Low.leaves (fun i : first lev ↦ W i.val)))
    (P : Patches G B rank J) (L : Lists G rank l B T P.starts copies Quant.f)
    (hab : Disjoint A (B ∪ T)) (hbt : Disjoint B T) (he : Disjoint (A ∪ B) E)
    (hle : F ≤ G) (hd : ∀ v, (F.neighborSet v).ncard ≤ Quant.f₀)
    (hu : ∀ v ∈ A, ∀ j, 40 ≤ (F.neighborSet v ∩ U j).ncard)
    (hy : ∀ v ∈ B, ∀ j, 40 ≤ (F.neighborSet v ∩ Y j).ncard)
    (hs : ∀ j, R.targets j = U j ∪ Y j) (ha : ∀ j, Disjoint (U j) (Y j))
    (avoid : ∀ i, Disjoint (W i).tree.verts ((A ∪ B) ∪ T))
    (disj : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (level : ∀ b, ∀ x ∈ (W b).leaves, rank x = lev b)
    (levels : ∀ b, lev b < l)
    (lo : ∀ b, lev b = 0 → Quant.Λ ≤ (W b).leaves.ncard)
    (hi : ∀ b, 1 ≤ lev b → n (lev b) ≤ (W b).leaves.ncard) :
    Nonempty (Access.Supply W (A ∪ B) T R F) := by
  obtain ⟨C₀,sep₀,att₀⟩ := low one_low p hd hu
    (fun i ↦ (avoid i.val).mono_right (Set.subset_union_left.trans Set.subset_union_left))
    (fun _ _ h ↦ disj (mt Subtype.ext h)) (fun i ↦ lo _ i.property)
  obtain ⟨M⟩ := P.prepare
  have hpos (i : ↥((first lev)ᶜ)) : 1 ≤ lev i.val :=
    Nat.one_le_iff_ne_zero.mpr i.property
  obtain ⟨C₁,sep₁,att₁⟩ := high (lev := fun i : ↥((first lev)ᶜ) ↦ lev i.val)
    (fun i ↦ W i.val) M L hbt hd hy
    (fun i ↦ (avoid i.val).mono_right (Set.union_subset_union Set.subset_union_right Set.Subset.rfl))
    (fun _ _ h ↦ disj (mt Subtype.ext h))
    (fun i ↦ level i.val) (fun i ↦ levels i.val) hpos (fun i ↦ hi _ (hpos i))
  exact merge R C₀ C₁ sep₀ sep₁ att₀ att₁ hs ha hle hab he avoid disj

end Chvatal.V49.Supply

end

/- Chvatal.V49.Supply.InstanceAll -/
section

/-!
# Attaching the rooted trees to the fifteen reserved trees

The permitted interiors of the exit paths are restricted to the union
of the reserved trees. This leaves the rest of the selected host set
available for the initial paths through the prescribed edge.
-/

namespace Chvatal.V49.Quant.Prepared.TreesAndPaths

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y} (T : P.TreesAndPaths)

def area : Set V := ⋃ i, (T.forest.tree i).verts

lemma area_subset : T.area ⊆ (↑P.reserves.host.selected : Set V) :=
  Set.iUnion_subset T.forest.contained

def reserved : Access.Reserved G T.area (Fin 15) :=
  ⟨T.forest.tree,T.forest.targets,fun i ↦ Set.subset_iUnion (fun j ↦ (T.forest.tree j).verts) i,
    T.forest.separate,T.forest.isTree,T.forest.subcubic,T.forest.allowed,T.forest.low⟩

lemma forty (v : V) (j : Fin 15) (a : Bool) :
    40 ≤ (P.reserves.host.factor.neighborSet v ∩ (↑(T.halves j a) : Set V)).ncard := by
  rw [← Join.offers_card]
  have h := T.access j a v
  have he : ξ * f₀ = 40 := by norm_num [ξ,f₀]
  rw [he] at h
  exact_mod_cast h

private lemma host_free (R : Prepared G x y) :
    Disjoint (((↑(R.classes .neg) : Set V) ∪ ↑(R.classes .pos)) ∪ ↑(R.classes .S₂))
      (↑R.reserves.host.selected : Set V) :=
  disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨disjoint_coe.mpr (R.class_host _),
    disjoint_coe.mpr (R.class_host _)⟩,disjoint_coe.mpr (R.class_host _)⟩

variable [Fintype I] (W : I → Access.Rooted G) (lev : I → ℕ)
    (hw : ∀ i, lev i = 0 → (W i).leaves ⊆ (↑(P.classes .W') : Set V))
    (avoid : ∀ i, Disjoint (W i).tree.verts
      (((↑(P.classes .neg) : Set V) ∪ ↑(P.classes .pos)) ∪ ↑(P.classes .S₂)))
    (disj : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (level : ∀ i, ∀ v ∈ (W i).leaves, P.rank v = lev i)
    (levels : ∀ i, lev i < lastLevel (Nat.card V))
    (lo : ∀ i, lev i = 0 → Λ ≤ (W i).leaves.ncard)
    (hi : ∀ i, 1 ≤ lev i → Supply.n (lev i) ≤ (W i).leaves.ncard)

include hw avoid disj level levels lo hi in
theorem supply :
    Nonempty (Access.Supply W ((↑(P.classes .neg) : Set V) ∪ ↑(P.classes .pos))
      (↑(P.classes .S₂)) T.reserved P.reserves.host.factor) := by
  have p := P.low_data (L := Supply.Low.leaves (fun i : Supply.first lev ↦ W i.val))
    (by rintro v ⟨i,hv⟩; exact hw i.val i.property hv)
    (by
      rintro v ⟨i,hv⟩
      rw [← P.rank_succ,level _ _ hv,show lev i.val = 0 from i.property])
  refine Supply.all_levels W lev T.reserved p P.supplyPatches P.supplyLists
    (U := fun j ↦ ↑(T.halves j false)) (Y := fun j ↦ ↑(T.halves j true))
    ?_ ?_ ?_ P.reserves.host.sub (fun v ↦ (P.reserves.host.degree v).le)
    (fun v _ j ↦ T.forty v j false) (fun v _ j ↦ T.forty v j true)
    ?_ (fun j ↦ disjoint_coe.mpr (T.apart j)) avoid disj level levels lo hi
  · exact disjoint_sup_right.mpr ⟨disjoint_coe.mpr (P.draw.disjoint (by decide)),
      disjoint_coe.mpr (P.draw.disjoint (by decide))⟩
  · exact disjoint_coe.mpr (P.draw.disjoint (by decide))
  · exact (host_free P).mono Set.subset_union_left T.area_subset
  · intro j
    rw [← coe_union]
    exact T.split j

include hw avoid disj level levels lo hi in
theorem accesses [Nonempty I]
    (off : ∀ i, Disjoint (W i).tree.verts (↑P.reserves.host.selected : Set V))
    (even : Even (Nat.card I)) :
    ∃ C : Access.Supply W ((↑(P.classes .neg) : Set V) ∪ ↑(P.classes .pos))
        (↑(P.classes .S₂)) T.reserved P.reserves.host.factor,
      ∃ M : Access.Prepared G (fun i ↦ (W i).root.val) T.area,
        M.item = (fun i ↦ (C.choice i).item) ∧ P.rest T.forest ⊆ M.remaining := by
  obtain ⟨C⟩ := T.supply W lev hw avoid disj level levels lo hi
  obtain ⟨M,he⟩ := Ten.Supply.prepared C ((host_free P).mono_right T.area_subset)
    (fun i ↦ (off i).mono_right T.area_subset) even
  refine ⟨C,M,he,?_⟩
  intro v hv
  have hf (i : I) : v ∉ (M.item i).vertices := by
    rw [he]
    intro hm
    exact Set.disjoint_right.mp (disjoint_sup_left.mpr ⟨off i,host_free P⟩) hv.1
      ((C.choice i).used hm)
  refine ⟨fun ⟨i,hi⟩ ↦ hf i hi,?_⟩
  rintro ⟨p,hp,hv'⟩
  have hm : v ∈ Access.pairedEnds M.exits.paths := ⟨p,hp,by
    by_contra hn
    exact hv.2 (M.exits.bundle.internal p hp _ hv' hn)⟩
  rw [M.exits.all] at hm
  obtain ⟨i,hi⟩ := hm
  exact hf i (.inl ((M.item i).switch.exits_subset hi))

end

end Chvatal.V49.Quant.Prepared.TreesAndPaths

end

/- Chvatal.V49.Supply.InstanceRest -/
section

/-!
# Vertices available for the remaining cover

Keep the strand and collector vertices in U. Removing U from the
remaining set leaves a region R containing the three classes for
finishing the cores, the protected vertices and the unused part of
the host. The rooted trees may meet U only at their own roots.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

def switchZone : Set V :=
  ((↑(P.classes .neg) : Set V) ∪ ↑(P.classes .pos)) ∪ ↑(P.classes .S₂)

def coverClasses : Set V :=
  (↑P.protectedSet : Set V) ∪ ((↑(P.classes .Af) : Set V) ∪ ↑(P.classes .Bf) ∪ ↑(P.classes .Cf))

lemma cover_host : Disjoint P.coverClasses (↑P.reserves.host.selected : Set V) :=
  disjoint_sup_left.mpr ⟨disjoint_coe.mpr P.protected_free,disjoint_sup_left.mpr
    ⟨disjoint_sup_left.mpr ⟨disjoint_coe.mpr (P.class_host _),
      disjoint_coe.mpr (P.class_host _)⟩,disjoint_coe.mpr (P.class_host _)⟩⟩

lemma cover_switch : Disjoint P.coverClasses P.switchZone := by
  have hh (c : Colour) (hn : c ≠ .A₀ ∧ c ≠ .A₀' ∧ c ≠ .A₀'' ∧ c ≠ .Af ∧ c ≠ .Bf ∧ c ≠ .Cf) :
      Disjoint (↑(P.classes c) : Set V) P.coverClasses := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hn
    refine disjoint_sup_right.mpr ⟨disjoint_coe.mpr ?_,disjoint_sup_right.mpr
      ⟨disjoint_sup_right.mpr ⟨disjoint_coe.mpr (P.draw.disjoint h₄),
        disjoint_coe.mpr (P.draw.disjoint h₅)⟩,disjoint_coe.mpr (P.draw.disjoint h₆)⟩⟩
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨P.draw.disjoint h₁,P.draw.disjoint h₂⟩,
        P.draw.disjoint h₃⟩,P.class_free c⟩
  exact (disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨hh .neg (by decide),hh .pos (by decide)⟩,
    hh .S₂ (by decide)⟩).symm

namespace TreesAndPaths

variable {P} (T : P.TreesAndPaths) {U R : Set V} {W : I → Access.Rooted G}
    (C : Access.Supply W ((↑(P.classes .neg) : Set V) ∪ ↑(P.classes .pos))
      (↑(P.classes .S₂)) T.reserved P.reserves.host.factor)
    (M : Access.Prepared G (fun i ↦ (W i).root.val) T.area)
    (he : M.item = (fun i ↦ (C.choice i).item))
    (rest : P.rest T.forest ⊆ M.remaining)
    (sep : Disjoint U (P.switchZone ∪ (↑P.reserves.host.selected : Set V)))
    (meets : ∀ i, (W i).tree.verts ∩ U ⊆ {(W i).root.val})

include he rest sep meets in
theorem remainder :
    ∃ R : Set V, Disjoint U R ∧
      M.remaining = (U ∪ R) \ Set.range (fun i ↦ (W i).root.val) ∧
      P.rest T.forest ⊆ R ∧
      ∀ v, v ∉ U → v ∉ P.switchZone ∪ (↑P.reserves.host.selected : Set V) →
        (∀ i, v ∉ (W i).tree.verts) → v ∈ R := by
  have used (i) : (M.item i).vertices ⊆ (W i).tree.verts ∪ P.switchZone := by
    rw [he]
    exact (C.choice i).used
  refine ⟨M.remaining \ U,Set.disjoint_sdiff_right,M.split_remaining ?_,?_,?_⟩
  · rintro v ⟨hv,hn⟩
    have hh := Set.disjoint_left.mp sep hv
    refine M.free (fun h ↦ hh (.inr (T.area_subset h))) ?_
    intro i hi
    have hm := (used i hi).resolve_right (fun h ↦ hh (.inl h))
    exact hn ⟨i,(show v = (W i).root.val from meets i ⟨hm,hv⟩).symm⟩
  · exact fun _ h ↦ ⟨rest h,fun hu ↦ Set.disjoint_left.mp sep hu (.inr h.1)⟩
  · intro v hu hh off
    refine ⟨M.free (fun h ↦ hh (.inr (T.area_subset h))) ?_,hu⟩
    exact fun i hi ↦ (used i hi).elim (off i) (fun h ↦ hh (.inl h))

include he rest sep meets in
theorem safe_remainder (hs : Disjoint U P.coverClasses)
    (ho : ∀ i, Disjoint (W i).tree.verts P.coverClasses) :
    ∃ R : Set V, Disjoint U R ∧
      M.remaining = (U ∪ R) \ Set.range (fun i ↦ (W i).root.val) ∧
      P.rest T.forest ⊆ R ∧ P.coverClasses ⊆ R := by
  obtain ⟨R,hd,hm,hr,hf⟩ := T.remainder C M he rest sep meets
  refine ⟨R,hd,hm,hr,?_⟩
  intro v hv
  exact hf v (Set.disjoint_right.mp hs hv)
    (Set.disjoint_left.mp (disjoint_sup_right.mpr ⟨P.cover_switch,P.cover_host⟩) hv)
    (fun i ↦ Set.disjoint_right.mp (ho i) hv)

theorem paths_for (hr : P.rest T.forest ⊆ R) (hs : P.coverClasses ⊆ R) :
    ∃ Q : Set (SwitchPath G),
      Cover G (R \ (↑P.coreVertices : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑P.protectedSet : Set V) ∩ (↑P.coreVertices : Set V) ∧
      (∀ i : ↥P.reserves.host.modules, Even ((Access.pairedEnds Q ∩ i.val).ncard)) ∧
      ∃ p ∈ Q, p.graph.Adj x y :=
  T.paths.2.2 R (Set.union_subset (fun _ h ↦ hs (.inl h)) hr)

end TreesAndPaths

end

end Chvatal.V49.Quant.Prepared

end
