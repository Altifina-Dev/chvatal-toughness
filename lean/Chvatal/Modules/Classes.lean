import Chvatal.Modules.Selections

/-!
# Disjoint classes within the first set

Apply the ordinary-list estimate to the available part of the
first set. Local factor lists retain half of their entries.
For the host factor, use the lengths of the restricted lists.
The shorter child lists are disjoint.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u v

variable {V I : Type u} [DecidableEq V] [Fintype V] [Fintype I] {G F : SimpleGraph V}
    {C : Type v} [Fintype C] {p : C → ℝ} {a : ℝ} {ℓ f : ℕ}

omit [Fintype C] in
lemma color_lists {X : Finset V} {S : I → Finset V} {n : I → ℕ}
    (h : Palette.{u,v} a p ℓ) (hs : Ordinary ℓ S n)
    (hx : ∀ i, n i ≤ 2 * (S i ∩ X).card) :
    ∃ Y, ColoredOn p X S Y := by
  let A (_ : PEmpty.{u+1}) := (∅ : Finset V)
  let m (_ : PEmpty.{u+1}) := (0 : ℕ)
  have hz : ∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate a * r / 2) := by
    intro x r
    have he : tests A m x r = ∅ := eq_empty_of_forall_notMem (fun i ↦ nomatch i)
    rw [he, card_empty, Nat.cast_zero, mul_zero]
    exact (Real.exp_pos _).le
  obtain ⟨Y,hy,_⟩ := mixed h hs hx (fun i ↦ nomatch i) (fun i ↦ nomatch i)
    (fun i ↦ nomatch i) hz
  exact ⟨Y,hy⟩

lemma remaining_bank {X : Finset V} (hd : ∀ x, (F.neighborSet x).ncard = f)
    (hy : ∀ x, f ≤ 4000 * (offers F X x).card) :
    Bank (initialRows F X) (f / 4000) f f := by
  have he : initialRows F X = rows (offers F X) (f / 4000) := by
    ext D
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, show f / 4000 ≤ (offers F X x).card by have := hy x; omega, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  rw [he]
  apply bank_rows
  · intro x
    exact (card_le_card (filter_subset_filter _ (subset_univ X))).trans (factor_card hd x).le
  · intro x
    refine (card_le_card ?_).trans (factor_card hd x).le
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hy).2).2.symm⟩

omit [Fintype V] in
lemma image_pullback {E D : Finset V} (Y : Finset ↥(↑E : Set V)) :
    (restrictTo (inclusion E) D ∩ Y).card = (D ∩ Y.image (inclusion E)).card := by
  have he : (restrictTo (inclusion E) D ∩ Y).image (inclusion E) = D ∩ Y.image (inclusion E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy, hy'⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2, mem_image_of_mem _ hy'⟩
    · intro hx
      obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨y, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩, rfl⟩
  rw [← he, card_image_of_injective _ (inclusion E).injective]

omit [Fintype V] in
lemma complement_image {E : Finset V} (Y : Finset ↥(↑E : Set V)) :
    (univ \ Y).image (inclusion E) = E \ Y.image (inclusion E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨y.property, ?_⟩
    intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    exact (mem_sdiff.mp hy).2 ((inclusion E).injective he ▸ hz)
  · intro hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_image.mpr ⟨⟨x,hx⟩, mem_sdiff.mpr ⟨mem_univ _, fun h ↦
      hn (mem_image_of_mem (inclusion E) h)⟩, rfl⟩

lemma reserve_children {X B : Finset V} {J : V → Finset V}
    (hd : (↑B : Set V).PairwiseDisjoint J)
    (hs : ∀ x ∈ B, J x ⊆ offers G univ x)
    (hl : ∀ x ∈ B, 5 ≤ (J x ∩ X).card) : Children G B X 5 := by
  choose L hL hsize using fun x hx ↦ exists_subset_card_eq (hl x hx)
  let A (x : V) := if hx : x ∈ B then L x hx else ∅
  have ha (x) (hx : x ∈ B) : A x ⊆ J x ∩ X ∧ (A x).card = 5 := by
    rw [show A x = L x hx by simp [A,hx]]
    exact ⟨hL x hx,hsize x hx⟩
  refine ⟨A, ?_, ?_⟩
  · intro x hx y hy hn
    exact (hd hx hy hn).mono ((ha x hx).1.trans inter_subset_left)
      ((ha y hy).1.trans inter_subset_left)
  · intro x hx
    refine ⟨(ha x hx).2, ?_⟩
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp ((ha x hx).1 hy)
    exact mem_filter.mpr ⟨hy', (mem_filter.mp (hs x hx hy)).2⟩

namespace Layout

variable {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}} (L : Layout G H l r)

abbrev EVertex := ↥(↑L.E : Set V)

def free := (univ : Finset L.EVertex) \ L.selected

lemma local_free (x : L.EVertex) :
    r.f ≤ 2 * (offers L.localFactor L.free x).card := by
  have hs : offers L.localFactor univ x \ L.selected = offers L.localFactor L.free x := by
    ext y
    simp [offers, free, and_comm]
  have he : offers L.localFactor univ x ∩ L.selected = offers L.localFactor L.selected x := by
    ext y
    simp [offers, and_comm]
  have hh := card_sdiff_add_card_inter (offers L.localFactor univ x) L.selected
  rw [hs,he,factor_card L.outside.regular] at hh
  have hx : 2 * ((offers L.localFactor L.selected x).card : ℝ) ≤ r.f := by
    linarith [(L.outside.localBounds x).2, Nat.cast_nonneg (α := ℝ) r.f]
  have hy : 2 * (offers L.localFactor L.selected x).card ≤ r.f := by exact_mod_cast hx
  omega

structure Classes (p : C → ℝ) (Y : C → Finset L.EVertex) (b : C) : Prop where
  subset : ∀ c, Y c ⊆ L.free
  disjoint : Pairwise (fun i j ↦ Disjoint (Y i) (Y j))
  host : ∀ c x, p c * r.f / 8000 ≤
    ((offers L.factor ((Y c).image (inclusion L.E)) x).card : ℝ)
  factor : ∀ c x, p c * r.f / 4 ≤ ((offers L.localFactor (Y c) x).card : ℝ) ∧
    ((offers L.localFactor (Y c) x).card : ℝ) ≤ 2 * p c * r.f
  children : Children G L.left ((Y b).image (inclusion L.E)) 5

lemma classes (hp : Probabilities p a) (h : Palette.{u,v} a p ℓ)
    (hl : ℓ ≤ r.e) (he : 40 ≤ r.e) (hf : ℓ ≤ r.f / 4000)
    (ha : r.f + 1 + r.f ≤ (r.f / 4000)^4)
    (b : C) (hb : p b = 1/4) : ∃ Y, L.Classes p Y b := by
  let X := L.E \ L.selected.image (inclusion L.E)
  let B := initialRows L.factor X
  obtain ⟨J,hd,hj⟩ := L.outside.children
  let D := childLists J L.left
  have hx (x) (hx : x ∈ L.left) : J x ⊆ X := (hj x hx).2.trans (filter_subset _ _)
  have he' : r.e ≤ r.f := (by have := r.outside.slots; omega : r.e ≤ r.m).trans
    r.outside.maxLength
  have hB := remaining_bank L.degree L.outside.remaining
  have hD := child_bank hd (fun x hx ↦ (hj x hx).1) hl he'
  have hs := restricted hB hD h.pos hf (Nat.div_le_self _ _) ha
    L.outside.regular (inclusion L.E)
  have hrow (W : Finset V) (hw : W ⊆ X) :
      (restrictTo (inclusion L.E) W ∩ L.free).card = W.card := by
    rw [image_pullback]
    unfold free
    rw [complement_image, inter_eq_left.mpr hw]
  have hfree (x : L.EVertex) :
      offers L.localFactor univ x ∩ L.free = offers L.localFactor L.free x := by
    ext; simp [offers, and_comm]
  have havail : ∀ i, lengths B D L.EVertex r.f i ≤
      2 * (rowsAt B D L.localFactor (inclusion L.E) i ∩ L.free).card := by
    rintro ((⟨_,x,rfl⟩ | ⟨_,x,hx',rfl⟩) | y)
    · change (offers L.factor X x).card ≤
        2 * (restrictTo (inclusion L.E) (offers L.factor X x) ∩ L.free).card
      rw [hrow (offers L.factor X x) (filter_subset _ _)]
      omega
    · change (J x).card ≤ 2 * (restrictTo (inclusion L.E) (J x) ∩ L.free).card
      rw [hrow _ (hx x hx')]
      omega
    · change r.f ≤ 2 * (offers L.localFactor univ y ∩ L.free).card
      rw [hfree]
      exact L.local_free y
  obtain ⟨Y,hy,hy',hc⟩ := color_lists h hs havail
  have hsub (c : C) : (Y c).image (inclusion L.E) ⊆ X := by
    unfold X
    rw [← complement_image]
    exact image_subset_image (hy c)
  have hkeep (W) (hw : W ∈ B ∪ D) (hw' : W ⊆ X) (c) :
      p c * W.card / 2 ≤ ((W ∩ (Y c).image (inclusion L.E)).card : ℝ) := by
    have hh : p c * (restrictTo (inclusion L.E) W ∩ L.free).card / 2 ≤
        ((restrictTo (inclusion L.E) W ∩ Y c).card : ℝ) := by
      rcases hw with hw|hw
      · exact (hc (.inl (.inl ⟨W,hw⟩)) c).1
      · exact (hc (.inl (.inr ⟨W,hw⟩)) c).1
    rwa [hrow _ hw', image_pullback] at hh
  refine ⟨Y,hy,hy',?_,?_,?_⟩
  · intro c x
    have hh := hkeep (offers L.factor X x) (Or.inl ⟨x,rfl⟩) (filter_subset _ _) c
    have hi : offers L.factor X x ∩ (Y c).image (inclusion L.E) =
        offers L.factor ((Y c).image (inclusion L.E)) x := by
      ext z
      exact ⟨fun h ↦ mem_filter.mpr ⟨(mem_inter.mp h).2,
        (mem_filter.mp (mem_inter.mp h).1).2⟩, fun h ↦ mem_inter.mpr
        ⟨filter_subset_filter _ (hsub c) h, (mem_filter.mp h).1⟩⟩
    rw [hi] at hh
    have h₀ : (r.f : ℝ) ≤ 4000 * (offers L.factor X x).card := by
      exact_mod_cast L.outside.remaining x
    linarith only [hh,mul_le_mul_of_nonneg_left h₀ (hp.pos.le.trans (hp.lower c))]
  · intro c x
    have hh := hc (.inr x) c
    change p c * (offers L.localFactor univ x ∩ L.free).card / 2 ≤
      ((offers L.localFactor univ x ∩ Y c).card : ℝ) ∧
        ((offers L.localFactor univ x ∩ Y c).card : ℝ) ≤
          2 * p c * (offers L.localFactor univ x ∩ L.free).card at hh
    have hi : offers L.localFactor univ x ∩ Y c = offers L.localFactor (Y c) x := by
      ext; simp [offers, and_comm]
    have h₀ : (r.f : ℝ) ≤ 2 * (offers L.localFactor L.free x).card := by
      exact_mod_cast L.local_free x
    have h₁ : (offers L.localFactor L.free x).card ≤ r.f :=
      (card_le_card (filter_subset_filter _ (subset_univ L.free))).trans
        (factor_card L.outside.regular x).le
    have h₂ := hp.pos.le.trans (hp.lower c)
    rw [hfree,hi] at hh
    refine ⟨?_,hh.2.trans ?_⟩
    · linarith only [hh.1,mul_le_mul_of_nonneg_left h₀ h₂]
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (by positivity)
  · refine reserve_children hd (fun x h ↦ (hj x h).2.trans
      (filter_subset_filter _ (subset_univ _))) ?_
    intro x h
    have hh := hkeep (J x) (Or.inr ⟨x,h,rfl⟩) (hx x h) b
    rw [hb, (hj x h).1] at hh
    have h' : (40:ℝ) ≤ r.e := by exact_mod_cast he
    have hh' : (5:ℝ) ≤ (J x ∩ (Y b).image (inclusion L.E)).card := by linarith
    exact_mod_cast hh'

end Layout

end

end Chvatal.Modules

/-!
# Disjoint layers for the short paths

There are 411 families, each with n+1 layers. The first
probability is reduced by a factor depending only on n so
that the total mass bound follows from the largest term.
The ratio of consecutive masses remains ten.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

abbrev Layer (n : ℕ) := Fin 411 × Fin (n+1)
abbrev TreeColor (n : ℕ) := Layer n ⊕ Bool

def base (n : ℕ) : ℝ := 1 / (8 * 412 * ((n:ℝ)+1) * 10^n)
def mass (n : ℕ) : TreeColor n → ℝ :=
  Sum.elim (fun i ↦ base n * 10^i.2.val) (fun _ ↦ 1/4)

variable {n : ℕ}

lemma base_pos (n : ℕ) : 0 < base n := by unfold base; positivity

lemma base_le (n : ℕ) : base n ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  have hh : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    (4:ℝ) ≤ 8*412*((n:ℝ)+1)) (le_mul_of_one_le_right (by positivity) hh)

lemma mass_step (i : Fin 411) (j : Fin n) :
    mass n (.inl (i,j.succ)) = 10 * mass n (.inl (i,j.castSucc)) := by
  change base n * 10^(j.val+1) = 10 * (base n * 10^j.val)
  rw [pow_succ]
  ring

lemma masses (n : ℕ) : Probabilities (mass n) (base n) := by
  have hp := base_pos n
  refine ⟨hp,?_,?_⟩
  · rintro (i|b)
    · exact le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))
    · exact base_le n
  · rw [Fintype.sum_sum_type]
    have hh : (∑ i : Layer n, mass n (.inl i)) ≤ ∑ _ : Layer n, base n * 10^n := by
      refine sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
        (Nat.le_of_lt_succ i.2.isLt)) hp.le
    refine le_trans (add_le_add_left hh _) ?_
    have he : (∑ b : Bool, mass n (.inr b)) = 1/2 := by norm_num [mass]
    rw [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    push_cast
    unfold base
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {X Y : Finset V} {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}} {L : Layout G H l r}

omit [Fintype V] in
lemma matching (h : Children F X Y 1) :
    ∃ e : ↥X ↪ ↥Y, ∀ x, F.Adj x.val (e x).val := by
  obtain ⟨J,hd,hj⟩ := h
  have hx (x : ↥X) : (J x.val).Nonempty :=
    card_pos.mp (by rw [(hj x.val x.property).1]; decide)
  choose e he using hx
  have he' (x : ↥X) := mem_filter.mp ((hj x.val x.property).2 (he x))
  let m (x : ↥X) : ↥Y := ⟨e x,(he' x).1⟩
  have hm : Function.Injective m := by
    intro x y heq
    have hh : e x = e y := congrArg Subtype.val heq
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hd x.property y.property hn) (he x) (hh.symm ▸ he y)
  exact ⟨⟨m,hm⟩,fun x ↦ (he' x).2⟩

abbrev bands {W : Type u} (Y : TreeColor n → Finset W)
    (i : Fin 411) (j : Fin (n+1)) := Y (.inl (i,j))

lemma Layout.Classes.matching {Y : TreeColor n → Finset L.EVertex}
    (h : L.Classes (mass n) Y (.inr false)) (i : Fin 411) (j : Fin n) :
    ∃ e : ↥(bands Y i j.castSucc) ↪ ↥(bands Y i j.succ),
      ∀ x, L.localFactor.Adj x.val (e x).val := by
  let c : TreeColor n := .inl (i,j.castSucc)
  let d : TreeColor n := .inl (i,j.succ)
  have hp := (masses n).pos.trans_le ((masses n).lower c)
  have hstep : mass n d = 10 * mass n c := mass_step i j
  have hh : (1:ℕ) * (2 * mass n c) ≤ mass n d / 4 := by rw [hstep]; linarith
  apply Modules.matching
  apply Modules.children
  intro X hx
  exact degree_hall (P := Y d) r.factor_positive (by positivity) hh
    (fun x _ ↦ by linarith only [(h.factor d x).1]) (fun y _ ↦ (h.factor c y).2) hx

end

end Chvatal.Modules

/-!
# Disjoint paths from the matchings

Index a path by its starting vertex. Its position in the
sequence of classes and this starting vertex are both recovered
uniquely from any vertex on the path.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

structure Paths (G : SimpleGraph V) (U : Fin (n+1) → Finset V) where
  vertex : ↥(U 0) × Fin (n+1) ↪ V
  initial : ∀ x, vertex (x,0) = x.val
  belongs : ∀ x j, vertex (x,j) ∈ U j
  adjacent : ∀ x (j : Fin n), G.Adj (vertex (x,j.castSucc)) (vertex (x,j.succ))

omit [DecidableEq V] in
lemma paths {U : Fin (n+1) → Finset V}
    (hd : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hs : ∀ j : Fin n, ∃ e : ↥(U j.castSucc) ↪ ↥(U j.succ),
      ∀ x, G.Adj x.val (e x).val) : Nonempty (Paths G U) := by
  choose e he using hs
  let f : ∀ j, ↥(U 0) ↪ ↥(U j) := Fin.induction (Function.Embedding.refl _)
    (fun j p ↦ p.trans (e j))
  let v (p : ↥(U 0) × Fin (n+1)) := (f p.2 p.1).val
  have hv : Function.Injective v := by
    rintro ⟨x,i⟩ ⟨y,j⟩ hij
    change (f i x).val = (f j y).val at hij
    have hh : i = j := by
      by_contra hn
      exact disjoint_left.mp (hd hn) (f i x).property (hij.symm ▸ (f j y).property)
    subst j
    exact Prod.ext ((f i).injective (Subtype.ext hij)) rfl
  refine ⟨⟨⟨v,hv⟩, ?_, fun x j ↦ (f j x).property, ?_⟩⟩
  · intro x
    change (f 0 x).val = x.val
    simp [f]
  · intro x j
    change G.Adj (f j.castSucc x).val (f j.succ x).val
    have hh : f j.succ = (f j.castSucc).trans (e j) := by simp [f]
    rw [hh]
    exact he j _

namespace Paths

variable {U : Fin (n+1) → Finset V} (D : Paths G U)

def support := univ.image D.vertex

def block (v : V) :=
  if h : v ∈ D.support then ((mem_image.mp h).choose.1).val else v

lemma mem (x : ↥(U 0)) (j : Fin (n+1)) : D.vertex (x,j) ∈ D.support :=
  mem_image_of_mem _ (mem_univ _)

lemma block_vertex (x : ↥(U 0)) (j : Fin (n+1)) : D.block (D.vertex (x,j)) = x.val := by
  rw [block,dite_eq_left (D.mem x j)]
  exact congrArg (fun z : ↥(U 0) × Fin (n+1) ↦ z.1.val)
    (D.vertex.injective (mem_image.mp (D.mem x j)).choose_spec.2)

lemma start_subset : U 0 ⊆ D.support := by
  intro x hx
  have hh := D.mem ⟨x,hx⟩ 0
  rwa [D.initial] at hh

lemma large : Large D.support (n+1) D.block := by
  intro x hx
  obtain ⟨⟨y,j⟩,_,rfl⟩ := mem_image.mp hx
  let g (i : Fin (n+1)) := D.vertex (y,i)
  have he : univ.image g ⊆ D.support.filter (fun z ↦ D.block z = D.block (D.vertex (y,j))) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨D.mem y i, (D.block_vertex y i).trans (D.block_vertex y j).symm⟩
  have hh := card_le_card he
  rwa [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (D.vertex.injective h)).2),
    card_univ,Fintype.card_fin] at hh

end Paths

end

end Chvatal.Modules
