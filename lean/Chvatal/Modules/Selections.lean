import Chvatal.Modules.Layout
import Chvatal.Modules.Rows

/-!
# Existence and order of the selection parameters

Choose the list thresholds before the factor degree. The two
power constants can be fixed at that stage too. After specifying
the degree and the lower bounds for the cores, choose the input
toughness of each nested draw from the inside out.
-/

namespace Chvatal.Modules

open Join.Sample
open scoped Classical

noncomputable section

universe u

variable {p c : ℝ} {ℓ f k m Q ρ : ℕ}

lemma inner_ready (hp : 0 < p) (hp' : p ≤ 1) (hcap : 5*p ≤ 1/2)
    (hs : Scale.{u,u,u} hp hp' ℓ) (hslots : 2*k ≤ m) (hm : ℓ ≤ m)
    (hf : m ≤ f) (hmin : ℓ ≤ f/2000) (hbudget : f + 1 + f ≤ (f/2000)^4)
    (hQ : 1 ≤ Q) (he : Even f) (ρ : ℕ) :
    ∃ t, 0 < t ∧ InnerData.{u} p ℓ f m k t Q ρ := by
  obtain ⟨t₀, ht, hr⟩ := ready hp hQ ((hs.pos.trans hm).trans hf) ℓ ρ
  let t := max t₀ (2*f*(2*f+1)+2*f)
  exact ⟨t, ht.trans_le (le_max_left _ _),
    hp, hp', hcap, hs, hr t (le_max_left _ _), hslots, hm, hf, hmin,
    hbudget, hQ, he, le_max_right _ _⟩

def Fits (r : Plan.{u}) (p c₁ c₂ : ℝ) (m e q Q' b f s n : ℕ) : Prop :=
  r.p = p ∧ r.c₁ = c₁ ∧ r.c₂ = c₂ ∧ r.m = m ∧ r.e = e ∧ r.q = q ∧
  r.Q' = Q' ∧ r.b = b ∧ r.f = f ∧ s ≤ r.t₁ ∧ n ≤ r.n₀

theorem plan (hp : 0 < p) (hcap : 5*p ≤ 1/2) (e m₁ : ℕ) :
    ∃ m : ℕ, m₁ ≤ m ∧ 1 ≤ m ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ f b : ℕ, Even f → m ≤ b → 4*b ≤ f → 4000*b*m ≤ f →
        4*f+1+f ≤ b^4 → f+1+f ≤ (f/2000)^4 →
      ∀ q Q' s n : ℕ, 1 ≤ Q' → ∃ r : Plan.{u}, Fits r p c₁ c₂ m e q Q' b f s n := by
  have hp' : p ≤ 1 := by linarith
  obtain ⟨ℓ, hs⟩ := scale.{u,u,u} (by norm_num : (0:ℝ) < 1/1000) (by norm_num)
  obtain ⟨ℓR, hsR⟩ := scale.{u,u,u} hp hp'
  obtain ⟨ℓE, hsE⟩ := scale.{u,u,u} (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  obtain ⟨c₁, hc₁, hx⟩ := extra (by norm_num : (0:ℝ) < 1/1000) (by norm_num)
    (Cuts.leaf_transfer.{u} 1) ℓ
  obtain ⟨c₂, hc₂, hxR⟩ := extra hp hp' (Cuts.leaf_transfer.{u} c₁) ℓR
  let m := m₁ + 10 + 2*e + ℓ + ℓR + ℓE
  have hm : 1 ≤ m := by unfold m; omega
  refine ⟨m, by unfold m; omega, hm, c₁, c₂, hc₁, hc₂, ?_⟩
  intro f b he hb hbf hload ha hbudget q Q' s n hQ
  have hm' : 2000*m ≤ f := by
    have hh := Nat.mul_le_mul_right m (show 2000 ≤ 4000*b by omega)
    exact hh.trans hload
  have he' : ℓE ≤ m := by unfold m; omega
  have hr' : ℓR ≤ m := by unfold m; omega
  obtain ⟨Q, hQ₁, hR⟩ := inner_ready hp hp' hcap hsR
    (by unfold m; omega : 2*5 ≤ m) hr' (by omega : m ≤ f) (by omega) hbudget
    (by decide : 1 ≤ 2) he q
  obtain ⟨QE, _, hE⟩ := inner_ready (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num)
    hsE (by unfold m; omega : 2*e ≤ m) he' (by omega : m ≤ f) (by omega) hbudget hQ he 1
  let cost := 2*f*(2*f+1)+2*f
  let t₁ := max s cost
  let n₀ := max n (2*t₁+1)
  let ρ := m*(n₀+2*t₁)
  obtain ⟨t₀, _, hr⟩ := ready (by norm_num : (0:ℝ) < 1/1000) hQ₁ (by omega : 0 < f) ℓ ρ
  let t := max t₀ (max cost (2*(n₀ + 2*t₁)+1))
  let m₀ := max (2*t+1) (2000*(2*Q+1))
  let ρE := 4 * m * b * moduleBound m₀ t f
  let r : Plan.{u} :=
    { f, b, m, m₀, n₀, t₁, t, Q, ρ, QE, ρE, q, Q', p, e, c₁, c₂, ℓ, ℓE, ℓR
      firstScale := hs
      toPlus := hr t (le_max_left _ _)
      plusCut := hx
      inside := hR
      insideCut := hxR
      outside := hE
      plusTough := hQ₁
      long := by unfold m at hb; omega
      low := hbf
      budget := ha
      moduleFactor := (le_max_left _ _).trans (le_max_right _ _)
      moduleOrder := le_max_left _ _
      plusOrder := le_max_right _ _
      coreOrder := le_max_right _ _
      coreFactor := le_max_right _ _
      coreExists := Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_right _ _))
      coreLists := le_refl _
      moduleLists := le_refl _
      load := hload }
  exact ⟨r, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_max_left _ _, le_max_left _ _⟩

theorem Plan.layout_threshold (r : Plan.{u}) (hfirst :
    ∀ Q ρ : ℕ, 0 < Q → ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Tough G t → 2 * t + 1 ≤ Nat.card V →
        ∀ H l, FirstSelection G H r.b r.f l Q ρ) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Tough G t → 2 * t + 1 ≤ Nat.card V →
        ∀ H l, 1 ≤ l → Nat.card V ≤ H l → Nonempty (Layout G H l r) := by
  have hp := r.outside.factor
  have hpos : 0 < r.QE := by
    have := r.factor_positive
    omega
  obtain ⟨t₁, ht, hh⟩ := hfirst r.QE r.ρE hpos
  refine ⟨max t₁ (2000*(2*r.QE+1)), ht.trans_le (le_max_left _ _), ?_⟩
  intro t hh' V _ _ G hg hn H l hl hsize
  exact layout (hh _ ((le_max_left _ _).trans hh') hg hn H l) hl hsize (by omega)

/-- The factor degree, density scale and lower bounds on core
toughness and order precede the final toughness threshold. -/
theorem layouts (hp : 0 < p) (hcap : 5*p ≤ 1/2) (e m₁ : ℕ) :
    ∃ m : ℕ, m₁ ≤ m ∧ 1 ≤ m ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ f b : ℕ, Even f → m ≤ b → 4*b ≤ f → 4000*b*m ≤ f →
        4*f+1+f ≤ b^4 → f+1+f ≤ (f/2000)^4 →
      ∀ q Q' s n : ℕ, 1 ≤ Q' →
      ∃ r : Plan.{u}, Fits r p c₁ c₂ m e q Q' b f s n ∧
      ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
          Tough G t → 2 * t + 1 ≤ Nat.card V →
          ∀ H l, 1 ≤ l → Nat.card V ≤ H l → Nonempty (Layout G H l r) := by
  obtain ⟨ℓ, _, he⟩ := first_selection.{u}
  obtain ⟨m, hm, hm', c₁, c₂, hc₁, hc₂, h⟩ := plan.{u} hp hcap e (max m₁ ℓ)
  refine ⟨m, (le_max_left _ _).trans hm, hm', c₁, c₂, hc₁, hc₂, ?_⟩
  intro f b h₁ h₂ h₃ h₄ h₅ h₆ q Q' s n hQ
  obtain ⟨r, hr⟩ := h f b h₁ h₂ h₃ h₄ h₅ h₆ q Q' s n hQ
  refine ⟨r, hr, r.layout_threshold ?_⟩
  obtain ⟨_,_,_,_,_,_,_,hb,hf,_⟩ := hr
  rw [hb, hf]
  exact he b f (by omega) (by omega) (by omega) h₁

end

end Chvatal.Modules

/-!
# The available lists for the remaining colors

The original lists lose few entries to E and to the first
module draw. A module factor list only loses vertices to its
own draw, and the cores lie outside both deleted sets.
-/

namespace Chvatal.Modules

open Finset SimpleGraph Join.Sample ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}}

namespace Layout

variable (L : Layout G H l r)

abbrev CoreIndex := Σ i : ↥L.modules, ↥(L.inside i).cores

abbrev CoreVertex (j : L.CoreIndex) := ↥j.2.val

def coreAt (j : L.CoreIndex) : SimpleGraph (L.CoreVertex j) :=
  (G.induce j.1.val).induce j.2.val

def coreFactor (j : L.CoreIndex) : SimpleGraph (L.CoreVertex j) :=
  (L.inside j.1).coreGraph j.2

def coreMap : Sigma L.CoreVertex ↪ V where
  toFun z := z.2.val.val
  inj' := by
    rintro ⟨⟨i, j⟩, x⟩ ⟨⟨i', j'⟩, y⟩ he
    have hh : Sigma.mk (β := Vertices L.modules) i x.val = Sigma.mk i' y.val :=
      (place L.packed.disjoint).injective he
    have hij : i = i' := congrArg Sigma.fst hh
    subst i'
    have hxy : x.val = y.val := Subtype.ext he
    have he' : Sigma.mk (β := Vertices (L.inside i).cores) j x = Sigma.mk j' y :=
      (place (L.inside i).packed.disjoint).injective hxy
    have hj : j = j' := congrArg Sigma.fst he'
    subst j'
    have h : x = y := Subtype.ext hxy
    subst y
    rfl

def removed := L.plusSet.image (place L.packed.disjoint)

def available := univ \ (L.E ∪ L.removed)

lemma core_available (z : Sigma L.CoreVertex) : L.coreMap z ∈ L.available := by
  obtain ⟨⟨i,j⟩,x⟩ := z
  have he : x.val.val ∉ L.E := (L.packed.good _ i.property).1 x.val.property
  have hp : x.val ∉ part (inc (Vertices L.modules) i) L.plusSet :=
    ((L.inside i).packed.good _ j.property).1 x.property
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  intro hh
  have hm := (mem_union.mp hh).resolve_left he
  obtain ⟨y, hy, he'⟩ := mem_image.mp hm
  have h : y = inc (Vertices L.modules) i x.val := (place L.packed.disjoint).injective he'
  exact hp (mem_part.mpr (h ▸ hy))

def original := firstBank L.levels L.factor L.patch r.b r.f

def moduleRows := factorLists (place L.packed.disjoint) (graphs L.moduleGraph)

def coreRows := factorLists L.coreMap (graphs L.coreFactor)

def allRows := L.original ∪ L.moduleRows ∪ L.coreRows

lemma rows_bank : Bank L.allRows r.b r.f (6*r.f) := by
  have hb : r.b ≤ r.f := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans r.low
  have ho := firstBank_ok L.valid L.merged L.degree hb
  have hm : Bank L.moduleRows r.b r.f r.f := factor_bank _ hb
    (degree_graphs (fun i ↦ (L.inside i).plus.degree))
  have hc : Bank L.coreRows r.b r.f r.f := factor_bank _ hb
    (degree_graphs (fun j ↦ (L.inside j.1).coreRegular j.2))
  rw [show 6*r.f = 4*r.f+r.f+r.f by omega]
  exact (ho.union hm).union hc

lemma module_available (D : Finset V) (hd : D ∈ L.moduleRows) :
    (D ∩ L.E).card = 0 ∧ 200 * (D ∩ L.removed).card ≤ D.card := by
  obtain ⟨⟨i,x⟩, rfl⟩ := hd
  let e := place L.packed.disjoint
  let F := graphs L.moduleGraph
  let v := inc (Vertices L.modules) i x
  have hh : (offers F univ v).image e ∩ L.E = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro z hz
    obtain ⟨hz, hz'⟩ := mem_inter.mp hz
    obtain ⟨⟨j,y⟩, _, rfl⟩ := mem_image.mp hz
    exact (L.packed.good _ j.property).1 y.property hz'
  have he : part e L.removed = L.plusSet := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, he'⟩ := mem_image.mp (mem_part.mp hz)
      exact e.injective he' ▸ hy
    · exact fun hz ↦ mem_part.mpr (mem_image_of_mem _ hz)
  change (((offers F univ v).image e ∩ L.E).card = 0 ∧
    200 * ((offers F univ v).image e ∩ L.removed).card ≤ ((offers F univ v).image e).card)
  rw [hh, card_empty, row_count, he, card_image_of_injective _ e.injective]
  have hdeg : ∀ z, (F.neighborSet z).ncard = r.f :=
    degree_graphs (fun j ↦ (L.inside j).plus.degree)
  rw [factor_card hdeg, Join.offers_card]
  have hc := (graph_parts L.moduleGraph).degree (le_refl _) i x L.plusSet
  rw [comap_graphs] at hc
  change _ ∧ 200 * ((graphs L.moduleGraph).neighborSet (inc (Vertices L.modules) i x) ∩
    (↑L.plusSet : Set (Sigma (Vertices L.modules)))).ncard ≤ r.f
  rw [← hc, ← Join.offers_card]
  have hb := ((L.inside i).plus.bounds x).2
  refine ⟨rfl, ?_⟩
  have hh' : 200 * ((offers (L.moduleGraph i)
      (part (inc (Vertices L.modules) i) L.plusSet) x).card : ℝ) ≤ r.f := by linarith
  exact_mod_cast hh'

lemma rows_available (D : Finset V) (hd : D ∈ L.allRows) : D.card ≤ 2 * (D ∩ L.available).card := by
  have hh : D ⊆ (D ∩ L.available) ∪ ((D ∩ L.E) ∪ (D ∩ L.removed)) := by
    intro x hx
    by_cases h : x ∈ L.E ∪ L.removed
    · rcases mem_union.mp h with h | h
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, h⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hx, h⟩))
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
  have hc := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rcases hd with (hd | hd) | hd
  · have hb := (L.balanced _ hd).2
    have hs : 200 * (D ∩ L.removed).card ≤ D.card := L.sparse D hd
    omega
  · have hb := L.module_available D hd
    omega
  · obtain ⟨x, rfl⟩ := hd
    have hsub : (offers (graphs L.coreFactor) univ x).image L.coreMap ⊆ L.available := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      exact L.core_available z
    rw [inter_eq_left.mpr hsub]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)

end Layout

end

end Chvatal.Modules

/-!
# Coloring the available vertices with core expansion

The same draw supplies factor and promotion-list bounds across
all parts. Expansion is obtained separately in every core.
-/

namespace Chvatal.Modules

open Finset SimpleGraph Join.Sample ShortTrees Probabilities
open scoped Classical

noncomputable section

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}} {C : Type v} [Fintype C]
    {p : C → ℝ} {a : ℝ} {ℓ R T : ℕ}

namespace Layout

variable (L : Layout G H l r)

def Shades (p : C → ℝ) (Y : C → Finset V) (R : ℕ) : Prop :=
  ColoredOn p L.available (row L.allRows) Y ∧
    ∀ c i, Expands (L.coreAt i)
      (part (inc L.CoreVertex i) (part L.coreMap (Y c))) R

theorem shade (hp : Probabilities p a) (hs : Palette.{u,v} a p ℓ)
    (hl : ℓ ≤ r.b) (ha : 6*r.f ≤ r.b^4)
    (ht : ℓ ≤ T) (hr : 50 * (R : ℝ) ≤ a / 2 * (49 * T))
    (ht' : 100*T ≤ r.t₁) :
    ∃ Y, L.Shades p Y R := by
  let D := graphs L.coreAt
  have hh (i : L.CoreIndex) : Tough (D.comap (inc L.CoreVertex i)) r.t₁ := by
    unfold D
    rw [comap_graphs]
    exact ((L.inside i.1).packed.good _ i.2.property).2.2.2
  have hn (i : L.CoreIndex) : 2*r.t₁+1 ≤ Nat.card (L.CoreVertex i) := by
    rw [Nat.card_coe_set_eq]
    exact r.coreOrder.trans ((L.inside i.1).packed.good _ i.2.property).2.2.1
  have he : ∀ I : Set (Sigma L.CoreVertex), D.IsIndepSet I →
      100*T*I.ncard ≤ (neighbors D I).ncard :=
    fun I hi ↦ (Nat.mul_le_mul_right _ ht').trans
      ((graph_parts L.coreAt).expansion hh hn I hi)
  obtain ⟨Y, hy, hx⟩ := colored_expansion hs hp (L.rows_bank.ordinary hl ha)
    (fun i ↦ L.rows_available i.val i.property) L.coreMap L.core_available ht hr he
  refine ⟨Y, hy, ?_⟩
  intro c i
  have h := (graph_parts L.coreAt).local_expansion (hx c) i
  rwa [comap_graphs] at h

variable {L} {Y : C → Finset V}

lemma Shades.bounds (h : L.Shades p Y R) (hp : Probabilities p a)
    (D : Finset V) (hd : D ∈ L.allRows) (c : C) :
    p c * D.card / 4 ≤ ((D ∩ Y c).card : ℝ) ∧
      ((D ∩ Y c).card : ℝ) ≤ 2 * p c * D.card := by
  have hc := h.1.2.2 ⟨D,hd⟩ c
  have hh : (D.card : ℝ) ≤ 2 * (D ∩ L.available).card := by exact_mod_cast L.rows_available D hd
  have h₀ := hp.pos.le.trans (hp.lower c)
  change p c * (D ∩ L.available).card / 2 ≤ ((D ∩ Y c).card : ℝ) ∧ _ at hc
  refine ⟨?_, hc.2.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hh h₀, hc.1]
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_left))
      (mul_nonneg (by norm_num) h₀)

lemma Shades.host (h : L.Shades p Y R) (hp : Probabilities p a) (c : C) (x : V) :
    p c * r.f / 4 ≤ ((offers L.factor (Y c) x).card : ℝ) := by
  have hb : r.b ≤ r.f := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans r.low
  have hh := (h.bounds hp (offers L.factor univ x)
    (Or.inl (Or.inl (factor_rows L.degree hb x))) c).1
  have he : offers L.factor univ x ∩ Y c = offers L.factor (Y c) x := by
    ext; simp [offers, and_comm]
  rwa [he, factor_card L.degree] at hh

lemma Shades.modules (h : L.Shades p Y R) (hp : Probabilities p a) (c : C)
    (i : ↥L.modules) (x : Vertices L.modules i) :
    p c * r.f / 4 ≤ ((offers (L.moduleGraph i)
      (part (inc (Vertices L.modules) i) (part (place L.packed.disjoint) (Y c))) x).card : ℝ) ∧
    ((offers (L.moduleGraph i)
      (part (inc (Vertices L.modules) i) (part (place L.packed.disjoint) (Y c))) x).card : ℝ) ≤
      2 * p c * r.f := by
  let e := place L.packed.disjoint
  let v := inc (Vertices L.modules) i x
  let F := graphs L.moduleGraph
  have hd : ∀ z, (F.neighborSet z).ncard = r.f :=
    degree_graphs (fun j ↦ (L.inside j).plus.degree)
  have hh := h.bounds hp ((offers F univ v).image e)
    (Or.inl (Or.inr ⟨v, rfl⟩)) c
  rw [row_count, card_image_of_injective _ e.injective, factor_card hd, Join.offers_card] at hh
  have he := (graph_parts L.moduleGraph).degree (le_refl _) i x (part e (Y c))
  rw [comap_graphs] at he
  rw [Join.offers_card, he]
  exact hh

lemma Shades.cores (h : L.Shades p Y R) (hp : Probabilities p a) (c : C)
    (i : L.CoreIndex) (x : L.CoreVertex i) :
    p c * r.f / 4 ≤ ((offers (L.coreFactor i)
      (part (inc L.CoreVertex i) (part L.coreMap (Y c))) x).card : ℝ) := by
  let v := inc L.CoreVertex i x
  let F := graphs L.coreFactor
  have hd : ∀ z, (F.neighborSet z).ncard = r.f :=
    degree_graphs (fun j ↦ (L.inside j.1).coreRegular j.2)
  have hh := (h.bounds hp ((offers F univ v).image L.coreMap) (Or.inr ⟨v, rfl⟩) c).1
  rw [row_count, card_image_of_injective _ L.coreMap.injective, factor_card hd,
    Join.offers_card] at hh
  have he := (graph_parts L.coreFactor).degree (le_refl _) i x (part L.coreMap (Y c))
  rw [comap_graphs] at he
  rw [Join.offers_card, he]
  exact hh

end Layout

end

end Chvatal.Modules

/-!
# Children from a degree comparison

Count edges to the available set twice. In particular every
vertex of a set using at most one two-hundredth of every
factor neighborhood can receive five distinct children in a
set using at least one thirty-second.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] {G F : SimpleGraph V}
    {B P X : Finset V} {f k : ℕ} {a d : ℝ}

lemma degree_hall (hf : 0 < f) (hd : 0 < d) (hm : k * d ≤ a)
    (hin : ∀ x ∈ B, a * f ≤ ((offers F P x).card : ℝ))
    (hout : ∀ y ∈ P, ((offers F B y).card : ℝ) ≤ d * f)
    (hx : X ⊆ B) : k * X.card ≤ (X.biUnion (offers F P)).card := by
  let N := X.biUnion (offers F P)
  have hn : N ⊆ P := biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
  have he (x) (hx : x ∈ X) : N.bipartiteAbove F.Adj x = offers F P x := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hn hy, h⟩
    · intro hy
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, (mem_filter.mp hy).2⟩
  have hh (y : V) : X.bipartiteBelow F.Adj y ⊆ offers F B y := by
    intro x h
    obtain ⟨hx', he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx hx', he.symm⟩
  have hlo : (X.card : ℝ) * (a * f) ≤ (∑ x ∈ X, (N.bipartiteAbove F.Adj x).card : ℕ) := by
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx'
    rw [he x hx']
    exact hin x (hx hx')
  have hhi : ((∑ y ∈ N, (X.bipartiteBelow F.Adj y).card : ℕ) : ℝ) ≤ (N.card : ℝ) * (d * f) := by
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy ↦ (Nat.cast_le.mpr (card_le_card (hh y))).trans (hout y (hn hy))
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow F.Adj] at hlo
  have hd : (k : ℝ) * X.card ≤ N.card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < d * f)
    linarith only [hlo, hhi, mul_le_mul_of_nonneg_right hm
      (mul_nonneg (Nat.cast_nonneg X.card) (Nat.cast_nonneg f))]
  exact_mod_cast hd

lemma five_children (hf : 0 < f) (hs : F ≤ G)
    (hin : ∀ x, (1/32 : ℝ) * f ≤ ((offers F P x).card : ℝ))
    (hout : ∀ y, ((offers F B y).card : ℝ) ≤ 5 * (1/1000) * f) :
    Children G B P 5 := by
  apply children
  intro X hx
  apply (degree_hall (P := P) hf (by norm_num : (0 : ℝ) < 5 * (1/1000))
    (by norm_num : (5:ℕ) * (5 * (1/1000 : ℝ)) ≤ 1/32)
    (fun x _ ↦ hin x) (fun y _ ↦ hout y) hx).trans
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hy, hs he⟩⟩

lemma Children.card (h : Children G B P k) : k * B.card ≤ P.card := by
  obtain ⟨J, hd, hj⟩ := h
  have hs : B.biUnion J ⊆ P := by
    refine biUnion_subset.mpr ?_
    intro x hx
    exact (hj x hx).2.trans (filter_subset _ _)
  have he := card_le_card hs
  rw [card_biUnion hd, sum_const_nat (fun x hx ↦ (hj x hx).1), Nat.mul_comm] at he
  exact he

variable [Fintype V] {H : ℕ → ℕ} {l : ℕ} {r : Plan}

lemma Layout.modules_nonempty [Nonempty V] (L : Layout G H l r)
    (hl : 1 ≤ l) (hn : Nat.card V ≤ H l) : L.modules.Nonempty := by
  by_contra h
  have hh := module_lists L.valid (r.firstScale.pos.trans r.long) L.closed hl hn
    L.balanced L.expand L.packed ((Nat.succ_pos _).trans_le r.moduleOrder)
    L.remainder.subset r.low r.load r.moduleLists
  have h₁ := hh.card
  have h₂ : L.left.card ≤ L.E.card :=
    (Nat.le_mul_of_pos_left _ (r.inside.scale.pos.trans r.inside.long)).trans h₁
  have he := L.remainder
  rw [Set.not_nonempty_iff_eq_empty.mp h, Set.sUnion_empty, Set.sdiff_empty] at he
  have h₃ := (↑L.E : Set V).ncard_add_ncard_compl
  rw [← he, Set.ncard_coe_finset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h₃
  have := Fintype.card_pos (α := V)
  have := L.size.2
  omega

section

variable {C : Type*} [Fintype C] {p : C → ℝ} {a : ℝ} {R : ℕ}
    {L : Layout G H l r} {Y : C → Finset V}

lemma Layout.Shades.host_children (h : L.Shades p Y R)
    (hp : Probabilities p a) {c : C} (hc : p c = 1/8) :
    Children G L.E (Y c) 5 := by
  refine five_children r.factor_positive L.sub ?_ ?_
  · intro x
    have hh := h.host hp c x
    rw [hc] at hh
    linarith
  · have hb : r.b ≤ r.f := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans r.low
    exact fun y ↦ (degree_first L.degree hb L.balanced y).2

lemma Layout.Shades.module_children (h : L.Shades p Y R)
    (hp : Probabilities p a) {c : C} (hc : p c = 1/8) (i : ↥L.modules) :
    Children (G.induce i.val) (part (inc (Vertices L.modules) i) L.plusSet)
      (part (inc (Vertices L.modules) i) (part (place L.packed.disjoint) (Y c))) 5 := by
  refine five_children r.factor_positive (L.inside i).plus.factor ?_
    (fun y ↦ ((L.inside i).plus.bounds y).2)
  intro x
  have hh := (h.modules hp c i x).1
  rw [hc] at hh
  linarith

end

end

end Chvatal.Modules

/-!
# Probabilities for the remaining sets

The small colors are the nine named sets together with the
connector classes. The two large colors are reserved for child
assignments. A single probability cutoff handles both groups.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

abbrev Color (d : ℕ) := (Fin 9 ⊕ Fin (10^7 * d)) ⊕ Bool

def weight (d k : ℕ) : Color d → ℝ :=
  Sum.elim (fun _ ↦ 1 / (k : ℝ)) (fun _ ↦ 1/8)

variable {d k : ℕ}

lemma probabilities (hk : 2 * (9 + 10^7*d) ≤ k) :
    Probabilities (weight d k) (1 / (k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  constructor
  · positivity
  · rintro (_ | _)
    · exact le_refl _
    · change 1 / (k : ℝ) ≤ 1 / 8
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 8 ≤ k by omega))
  · have he : (∑ c, weight d k c) =
        (9 + 10^7 * (d : ℝ)) * (1 / k) + 2 * (1/8) := by
      simp [weight, Fintype.sum_sum_type, nsmul_eq_mul]
      ring_nf
      simp
    rw [he]
    have h : 2 * (9 + 10^7 * (d : ℝ)) ≤ k := by exact_mod_cast hk
    rw [← div_eq_mul_one_div, ← le_sub_iff_add_le, div_le_iff₀ hk']
    linarith

lemma shade_threshold (hk : 2 * (9 + 10^7*d) ≤ k) (R : ℕ) :
    ∃ ℓ T : ℕ, ∀ {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
      {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}},
      ℓ ≤ r.b → 6*r.f ≤ r.b^4 → 100*T ≤ r.t₁ →
        ∀ L : Layout G H l r, ∃ Y, L.Shades (weight d k) Y R := by
  let a := 1 / (k : ℝ)
  have hp := probabilities hk
  have ha : a ≤ 1 := (hp.lower (.inr true)).trans (by change (1:ℝ)/8 ≤ 1; norm_num)
  obtain ⟨ℓ,hs⟩ := Probabilities.palette.{u,0} hp ha
  have hpos : 0 < a := hp.pos
  obtain ⟨T,ht⟩ := exists_nat_gt ((50 * (R:ℝ)) / (a/2 * 49))
  refine ⟨ℓ,max ℓ T, ?_⟩
  intro V _ _ G H l r hl hf h L
  refine L.shade hp hs hl hf (le_max_left _ _) ?_ h
  have hh := ht.le.trans (Nat.cast_le.mpr (le_max_right ℓ T))
  rw [div_le_iff₀ (by positivity)] at hh
  change _ ≤ a / 2 * _
  linarith only [hh]

end

end Chvatal.Modules
