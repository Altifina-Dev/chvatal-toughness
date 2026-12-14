import Chvatal.ShortTrees
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short paths and surviving labels (Section 4.3)

A surviving vertex in the linking set is represented by itself when
it belongs to the starting set, and otherwise by any surviving factor
neighbor in the starting set. Two representatives of the same or of
adjacent surviving vertices can be joined in at most three steps.
-/

namespace Chvatal.Join

open Finset ShortTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {G F : SimpleGraph V}
    {L P X Y : Finset V} {p : Route V} {x y u v : V}

/-- A path of length one, two or three, specified by its endpoints and
its internal vertices, with the order of the internal vertices witnessed. -/
def Short (G : SimpleGraph V) (P L : Finset V) (p : Route V) : Prop :=
  p.start ∈ P ∧ p.stop ∈ P ∧ p.start ≠ p.stop ∧
  ((p.inside = ∅ ∧ G.Adj p.start p.stop) ∨
    (∃ x ∈ L \ P, p.inside = {x} ∧ G.Adj p.start x ∧ G.Adj x p.stop) ∨
    (∃ x ∈ L \ P, ∃ y ∈ L \ P, p.inside = {x, y} ∧ G.Adj p.start x ∧
      G.Adj x y ∧ G.Adj y p.stop))

lemma Short.valid (h : Short G P L p) : p.Valid G P := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro c hc
  have ha : p.start ∈ p.used := mem_insert_self _ _
  have hb : p.stop ∈ p.used := mem_insert_of_mem (mem_insert_self _ _)
  have hi : p.inside ⊆ p.used :=
    Subset.trans (subset_insert _ _) (subset_insert _ _)
  rcases h.2.2.2 with ⟨_, he⟩ | ⟨x, _, he, hx, hy⟩ | ⟨x, _, y, _, he, hx, hxy, hy⟩
  · exact hc _ ha _ hb he
  · have hm : x ∈ p.used := hi (by simp [he])
    exact (hc _ ha _ hm hx).trans (hc _ hm _ hb hy)
  · have hm : x ∈ p.used := hi (by simp [he])
    have hn : y ∈ p.used := hi (by simp [he])
    exact (hc _ ha _ hm hx).trans ((hc _ hm _ hn hxy).trans (hc _ hn _ hb hy))

lemma Short.inside (h : Short G P L p) : p.inside ⊆ L \ P ∧ p.inside.card ≤ 2 := by
  rcases h.2.2.2 with ⟨he, _⟩ | ⟨x, hx, he, _⟩ | ⟨x, hx, y, hy, he, _, hxy, _⟩
  · simp [he]
  · simp [he, hx]
  · rw [he]
    exact ⟨insert_subset hx (singleton_subset_iff.mpr hy), by simp [hxy.ne]⟩

/-- Endpoints in X and interiors meeting Y are forbidden. -/
def Respects (G : SimpleGraph V) (P L X Y : Finset V) {A : Type*} (c : V → A) : Prop :=
  ∀ p, Short G P L p → p.start ∉ X → p.stop ∉ X → Disjoint p.inside Y →
    c p.start = c p.stop

/-- An eligible representative u of the vertex x of L. -/
def Represents (F : SimpleGraph V) (P L X Y : Finset V) (x u : V) : Prop :=
  u ∈ P \ X ∧ (x = u ∨ (x ∈ L \ P ∧ x ∉ Y ∧ F.Adj x u))

variable {A : Type*} {c : V → A}

lemma Respects.same_or_adjacent (hc : Respects G P L X Y c) (hf : F ≤ G)
    (hu : Represents F P L X Y x u) (hv : Represents F P L X Y y v)
    (hxy : x = y ∨ G.Adj x y) : c u = c v := by
  obtain ⟨⟨huP, huX⟩, h₁⟩ := And.intro (mem_sdiff.mp hu.1) hu.2
  obtain ⟨⟨hvP, hvX⟩, h₂⟩ := And.intro (mem_sdiff.mp hv.1) hv.2
  by_cases huv : u = v
  · exact congrArg c huv
  have use : ∀ D, Short G P L ⟨u, v, D⟩ → Disjoint D Y → c u = c v :=
    fun D h ↦ hc ⟨u, v, D⟩ h huX hvX
  rcases h₁ with rfl | ⟨hx, hxY, hxu⟩ <;> rcases h₂ with rfl | ⟨hy, hyY, hyv⟩
  · exact use ∅ ⟨huP, hvP, huv, Or.inl ⟨rfl, hxy.resolve_left huv⟩⟩ (by simp)
  · have hne : x ≠ y := fun h ↦ (mem_sdiff.mp hy).2 (h ▸ huP)
    exact use {y} ⟨huP, hvP, huv, Or.inr (Or.inl
      ⟨y, hy, rfl, hxy.resolve_left hne, hf hyv⟩)⟩ (by simp [hyY])
  · have hne : x ≠ y := fun h ↦ (mem_sdiff.mp hx).2 (h ▸ hvP)
    exact use {x} ⟨huP, hvP, huv, Or.inr (Or.inl
      ⟨x, hx, rfl, hf hxu.symm, hxy.resolve_left hne⟩)⟩ (by simp [hxY])
  · rcases hxy with rfl | hxy
    · exact use {x} ⟨huP, hvP, huv, Or.inr (Or.inl
        ⟨x, hx, rfl, hf hxu.symm, hf hyv⟩)⟩ (by simp [hxY])
    · exact use {x, y} ⟨huP, hvP, huv, Or.inr (Or.inr
        ⟨x, hx, y, hy, rfl, hf hxu.symm, hxy, hf hyv⟩)⟩ (by simp [hxY, hyY])

/-- Common parameters for the simultaneous joining lemma. -/
structure Parameters where
  f : ℕ
  j : ℕ
  m : ℕ
  D : ℕ
  t : ℝ
  μ : ℝ
  lam : ℝ
  hf : 0 < f
  hj : 0 < j
  hm : 0 < m
  ht : 0 < t
  hμ : 0 < μ
  hlam : 0 < lam
  cost : 4 * (j : ℝ) * ((2 + D + 1 / μ) / t + (1 + (1 + D) / lam) / m) ≤ 1

/-- Real-valued toughness of an induced graph. -/
def ToughOn (G : SimpleGraph V) (L : Finset V) (t : ℝ) : Prop :=
  ∀ Z : Set ↥(↑L : Set V),
    2 ≤ Nat.card ((G.induce (↑L : Set V)).induce Zᶜ).ConnectedComponent →
      t * Nat.card ((G.induce (↑L : Set V)).induce Zᶜ).ConnectedComponent ≤ Z.ncard

/-- The factor is only used through a maximum degree and the two
neighborhood inequalities. -/
structure Input (r : Parameters) (G F : SimpleGraph V) (P L : Finset V)
    (b : V → V) : Prop where
  subset : F ≤ G
  deg : ∀ v, (F.neighborSet v).ncard ≤ r.f
  large : Large P r.m b
  nonempty : P.Nonempty
  places : P ⊆ L ∨ Disjoint P L
  incoming : ∀ x ∈ L, r.μ * r.f ≤ ((offers F P x).card : ℝ)
  outgoing : ∀ x ∈ P, r.lam * r.f ≤ ((offers F L x).card : ℝ)
  tough : ToughOn G L r.t

variable [Fintype V] {t : ℝ} {M : Finset V}

/-- Count labels on an induced subgraph of L by the toughness
estimate for the vertices deleted from L. -/
lemma ToughOn.labels [DecidableEq A] (ht : ToughOn G L t) (hpos : 0 < t)
    (hm : M ⊆ L) (hc : ∀ x ∈ M, ∀ y ∈ M, G.Adj x y → c x = c y) :
    ((M.image c).card : ℝ) ≤ 1 + ((L \ M).card : ℝ) / t := by
  let W := (↑L : Set V)
  let Z := {x : W | x.val ∉ M}
  let H := (G.induce W).induce Zᶜ
  have hz : Z.ncard ≤ (L \ M).card := by
    have hh : Subtype.val '' Z ⊆ (↑(L \ M) : Set V) := by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_sdiff.mpr ⟨v.property, hv⟩
    have := Set.ncard_le_ncard hh
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at this
    exact this
  have hv : ∀ x : ↥(Zᶜ : Set W), x.val.val ∈ M :=
    fun x ↦ of_not_not x.property
  have he : ∀ x y, H.Reachable x y → c x.val.val = c y.val.val := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u w _ h _ ih => exact (hc _ (hv u) _ (hv w) h).trans ih
  let q (x : ↥(Zᶜ : Set W)) : ↥(M.image c) := ⟨_, mem_image_of_mem c (hv x)⟩
  let g : H.ConnectedComponent → ↥(M.image c) :=
    Quot.lift q (fun x y h ↦ Subtype.ext (he x y h))
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx, hcx⟩ := mem_image.mp z.property
    have hx' : (⟨x, hm hx⟩ : W) ∉ Z := fun h ↦ h hx
    exact ⟨H.connectedComponentMk ⟨⟨x, hm hx⟩, hx'⟩, Subtype.ext hcx⟩
  have hcard := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_eq_fintype_card (α := ↥(M.image c)), Fintype.card_coe] at hcard
  by_cases h : 2 ≤ Nat.card H.ConnectedComponent
  · have hh : (Nat.card H.ConnectedComponent : ℝ) ≤ ((L \ M).card : ℝ) / t := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (ht Z h).trans (by exact_mod_cast hz)
    have h' : ((M.image c).card : ℝ) ≤ (Nat.card H.ConnectedComponent : ℝ) := by
      exact_mod_cast hcard
    linarith
  · have hh : (M.image c).card ≤ 1 := by omega
    have hh' : ((M.image c).card : ℝ) ≤ 1 := by exact_mod_cast hh
    exact hh'.trans (le_add_of_nonneg_right (by positivity))

/-- Losing all eligible neighbors in a deletion of size d can affect
at most d divided by the required factor fraction many vertices. -/
noncomputable def blocked (F : SimpleGraph V) (M P X : Finset V) :=
  M.filter (fun x ↦ offers F P x ⊆ X)

lemma blocked_bound {f : ℕ} (hf : 0 < f) (ht : 0 < t)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (hmin : ∀ x ∈ M, t * f ≤ ((offers F P x).card : ℝ)) (X : Finset V) :
    ((blocked F M P X).card : ℝ) ≤ (X.card : ℝ) / t := by
  let B := blocked F M P X
  have he : (∑ x ∈ B, (X.bipartiteAbove F.Adj x).card) =
      ∑ y ∈ X, (B.bipartiteBelow F.Adj y).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow F.Adj
  have hlo : (∑ _x ∈ B, t * (f : ℝ)) ≤
      ∑ x ∈ B, ((X.bipartiteAbove F.Adj x).card : ℝ) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨hx', hsub⟩ := mem_filter.mp hx
    have hh : offers F P x ⊆ X.bipartiteAbove F.Adj x :=
      fun _ hy ↦ mem_filter.mpr ⟨hsub hy, (mem_filter.mp hy).2⟩
    exact (hmin _ hx').trans (Nat.cast_le.mpr (card_le_card hh))
  have hhi : (∑ y ∈ X, (B.bipartiteBelow F.Adj y).card) ≤ ∑ _y ∈ X, f := by
    apply sum_le_sum
    intro y _
    have hsub : (↑(B.bipartiteBelow F.Adj y) : Set V) ⊆ F.neighborSet y :=
      fun _ hx ↦ (show F.Adj _ y from (mem_filter.mp hx).2).symm
    have := (Set.ncard_le_ncard hsub).trans (hdeg y)
    rwa [Set.ncard_coe_finset] at this
  have hsum : (∑ _y ∈ X, f) = X.card * f := sum_const_nat (fun _ _ ↦ rfl)
  rw [← Nat.cast_sum, he, sum_const, nsmul_eq_mul] at hlo
  rw [hsum] at hhi
  have hfin := hlo.trans (Nat.cast_le.mpr hhi)
  rw [Nat.cast_mul, ← mul_assoc] at hfin
  exact (le_div_iff₀ ht).mpr ((mul_le_mul_iff_left₀ (by exact_mod_cast hf :
    (0 : ℝ) < f)).mp hfin)

variable {r : Parameters} {b : V → V}

/-- Count labels witnessed inside the tough linking set. -/
lemma Input.active [DecidableEq A] (h : Input r G F P L b)
    (hc : Respects G P L X Y c) :
    ∃ D : Finset A, (D.card : ℝ) ≤
        1 + ((X.card : ℝ) + Y.card + (X.card : ℝ) / r.μ) / r.t ∧
      ∀ u ∈ P, c u ∉ D → u ∈ X ∪ blocked F P L Y := by
  let M := L.filter (fun x ↦ ∃ u, Represents F P L X Y x u)
  have he : ∀ x, ∃ u, x ∈ M → Represents F P L X Y x u := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨x, fun hy ↦ (hx hy).elim⟩
  choose v hv using he
  let d (x : V) := c (v x)
  have hd : ∀ x ∈ M, ∀ y ∈ M, G.Adj x y → d x = d y :=
    fun x hx y hy hxy ↦ hc.same_or_adjacent h.subset (hv x hx) (hv y hy) (Or.inr hxy)
  have hsub : L \ M ⊆ X ∪ Y ∪ blocked F L P X := by
    intro x hx
    obtain ⟨hxL, hn⟩ := mem_sdiff.mp hx
    by_cases hxX : x ∈ X
    · exact mem_union_left _ (mem_union_left _ hxX)
    by_cases hxY : x ∈ Y
    · exact mem_union_left _ (mem_union_right _ hxY)
    have hxp : x ∉ P := fun hxP ↦
      hn (mem_filter.mpr ⟨hxL, x, mem_sdiff.mpr ⟨hxP, hxX⟩, Or.inl rfl⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hxL, ?_⟩
    intro u hu
    obtain ⟨huP, hadj⟩ := mem_filter.mp hu
    by_contra huX
    exact hn (mem_filter.mpr ⟨hxL, u, mem_sdiff.mpr ⟨huP, huX⟩,
      Or.inr ⟨mem_sdiff.mpr ⟨hxL, hxp⟩, hxY, hadj⟩⟩)
  have hcost : ((L \ M).card : ℝ) ≤ (X.card : ℝ) + Y.card + (X.card : ℝ) / r.μ := by
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    have hu' := hu.trans (Nat.add_le_add_right (card_union_le _ _) _)
    have cast : ((L \ M).card : ℝ) ≤
        (X.card : ℝ) + Y.card + (blocked F L P X).card := by exact_mod_cast hu'
    exact cast.trans (add_le_add_right (blocked_bound r.hf r.hμ h.deg h.incoming X) _)
  have hm : M ⊆ L := filter_subset _ _
  refine ⟨M.image d, (h.tough.labels r.ht hm hd).trans
    (add_le_add_right (div_le_div_of_nonneg_right hcost r.ht.le) _), ?_⟩
  intro u hu hn
  by_cases huX : u ∈ X
  · exact mem_union_left _ huX
  have hnone : ∀ x ∈ L, ¬ Represents F P L X Y x u := by
    intro x hx hx'
    have hxm : x ∈ M := mem_filter.mpr ⟨hx, u, hx'⟩
    exact hn (mem_image.mpr
      ⟨x, hxm, hc.same_or_adjacent h.subset (hv x hxm) hx' (Or.inl rfl)⟩)
  rcases h.places with hpl | hpl
  · exact (hnone _ (hpl hu) ⟨mem_sdiff.mpr ⟨hu, huX⟩, Or.inl rfl⟩).elim
  · apply mem_union_right
    refine mem_filter.mpr ⟨hu, ?_⟩
    intro x hx
    obtain ⟨hxl, hadj⟩ := mem_filter.mp hx
    by_contra hxY
    exact hnone _ hxl ⟨mem_sdiff.mpr ⟨hu, huX⟩, Or.inr
      ⟨mem_sdiff.mpr ⟨hxl, disjoint_left.mp hpl.symm hxl⟩, hxY, hadj.symm⟩⟩

omit [Fintype V] in
/-- Each absent label accounts for at least one whole node. -/
lemma missing [DecidableEq A] (hlarge : Large P r.m b) (D : Finset A)
    (hb : ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y)
    (hbad : ∀ u ∈ P, c u ∉ D → u ∈ M) : (P.image c \ D).card * r.m ≤ M.card := by
  let W := P.image c \ D
  have hc : (∑ _w ∈ W, r.m) = W.card * r.m := sum_const_nat (fun _ _ ↦ rfl)
  have hlo : (∑ _w ∈ W, r.m) ≤ ∑ w ∈ W, (P.filter (fun x ↦ c x = w)).card := by
    refine sum_le_sum ?_
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_sdiff.mp hw).1
    refine (hlarge x hx).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hy', hyb⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy', hb _ hy' _ hx hyb⟩
  rw [hc, sum_card_fiberwise_eq_card_filter] at hlo
  exact hlo.trans (card_le_card (fun _ hx ↦ hbad _ (mem_filter.mp hx).1
    (mem_sdiff.mp (mem_filter.mp hx).2).2))

noncomputable def Parameters.fee (r : Parameters) (u v : ℝ) :=
  (u + v + u / r.μ) / r.t + (u + v / r.lam) / r.m

/-- The full count for one partition and an arbitrary deletion. -/
lemma Input.bound [DecidableEq A] (h : Input r G F P L b)
    (hc : Respects G P L X Y c)
    (hb : ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y) :
    ((P.image c).card : ℝ) ≤ 1 + r.fee X.card Y.card := by
  obtain ⟨D, hd, hbad⟩ := h.active hc
  have hl := (missing h.large D hb hbad).trans (card_union_le _ _)
  have h₁ : ((P.image c \ D).card : ℝ) * r.m ≤
      (X.card : ℝ) + (blocked F P L Y).card := by exact_mod_cast hl
  have h₂ := blocked_bound r.hf r.hlam h.deg h.outgoing Y
  have hm : (0 : ℝ) < r.m := by exact_mod_cast r.hm
  have hmiss : ((P.image c \ D).card : ℝ) ≤ (X.card + (Y.card : ℝ) / r.lam) / r.m :=
    (le_div_iff₀ hm).mpr (h₁.trans (add_le_add_right h₂ _))
  have hnat : (P.image c).card ≤ (P.image c \ D).card + D.card := by
    have := card_sdiff_add_card_inter (P.image c) D
    have hh : (P.image c ∩ D).card ≤ D.card := card_le_card inter_subset_right
    omega
  have hreal : ((P.image c).card : ℝ) ≤
      ((P.image c \ D).card : ℝ) + D.card := by exact_mod_cast hnat
  unfold Parameters.fee
  linarith only [hreal, hd, hmiss]

end Chvatal.Join
