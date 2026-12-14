import Chvatal.Assembly.Setup

/-!
# The level and region data for the switches

Restrict the simultaneous patch graph to the patches and
shift the level index down by one. Only the vertices on the
411 reserved trees will be used to connect exits.
-/

namespace Chvatal.Assembly

open Finset SimpleGraph Modules
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)

open ShortTrees Access

def band (j : Fin 8) : Set V := ↑(D.colors (named j.castSucc))

def protectedSet : Set V := ↑(D.layout.protectedColors D.colors)

def exterior : Set V := (↑D.layout.marks : Set V) ∪ ↑D.connectors

def base : Set V := ↑D.layout.E

def exitsArea : Set V := ⋃ i, (D.trees.tree i).verts

def safe : Set V := protectedSet D ∪ (band D 2 ∪ band D 3 ∪ band D 4)

def reserves : Set V := band D 6 ∪ band D 7

def strandArea : Set V := band D 0 ∪ band D 1

def privateArea : Set V := exterior D ∪ band D 5

def zones : Set V := strandArea D ∪ privateArea D

lemma band_disjoint {i j : Fin 8} (h : i ≠ j) : Disjoint (band D i) (band D j) := by
  apply Finset.disjoint_coe.mpr
  apply D.shades.1.2.1
  intro he
  exact h (Fin.castSucc_injective _ (Sum.inl.inj (Sum.inl.inj he)))

lemma band_protected (i : Fin 8) : Disjoint (band D i) (protectedSet D) :=
  Finset.disjoint_coe.mpr (D.regions (show namedRegion d i ≠ .protectedSet by
    simp [namedRegion]))

lemma band_base (i : Fin 8) : Disjoint (band D i) (base D) :=
  Finset.disjoint_coe.mpr (D.regions (show namedRegion d i ≠ .first by simp [namedRegion]))

lemma band_exterior (i : Fin 8) : Disjoint (band D i) (exterior D) := by
  apply disjoint_sup_right.mpr
  exact ⟨Finset.disjoint_coe.mpr (D.regions (show namedRegion d i ≠ .marks by simp [namedRegion])),
    Finset.disjoint_coe.mpr (D.connectors_disjoint (i := namedRegion d i)
      (by simp [namedRegion,connectorRegion,named,connector,small]))⟩

lemma exterior_protected : Disjoint (exterior D) (protectedSet D) := by
  exact disjoint_sup_left.mpr ⟨Finset.disjoint_coe.mpr
    (D.regions (show Region.marks (d := d) ≠ .protectedSet by simp)),
    (Finset.disjoint_coe.mpr (D.connectors_disjoint (i := .protectedSet)
      (by simp [connectorRegion]))).symm⟩

lemma exterior_base : Disjoint (exterior D) (base D) := by
  exact disjoint_sup_left.mpr ⟨Finset.disjoint_coe.mpr
    (D.regions (show Region.marks (d := d) ≠ .first by simp)),
    (Finset.disjoint_coe.mpr (D.connectors_disjoint (i := .first)
      (by simp [connectorRegion]))).symm⟩

lemma zones_apart : Disjoint (strandArea D) (privateArea D) := by
  simp only [strandArea, privateArea, Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨band_exterior D _,band_exterior D _⟩,
    band_disjoint D (by decide),band_disjoint D (by decide)⟩

lemma zones_base : Disjoint (zones D ∪ reserves D) (base D) := by
  simp only [zones,strandArea,privateArea,reserves,Set.disjoint_union_left]
  exact ⟨⟨⟨band_base D _,band_base D _⟩,exterior_base D,band_base D _⟩,band_base D _,band_base D _⟩

lemma zones_reserves : Disjoint (zones D) (reserves D) := by
  simp only [zones,strandArea,privateArea,reserves,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨⟨band_disjoint D (by decide),band_disjoint D (by decide)⟩,
    (band_exterior D _).symm,band_disjoint D (by decide)⟩,
    ⟨band_disjoint D (by decide),band_disjoint D (by decide)⟩,
    (band_exterior D _).symm,band_disjoint D (by decide)⟩

lemma safe_band {i : Fin 8} (ha : i ≠ 2) (hb : i ≠ 3) (hc : i ≠ 4) :
    Disjoint (band D i) (safe D) := by
  simp only [safe, Set.disjoint_union_right]
  exact ⟨band_protected D _,⟨band_disjoint D ha,band_disjoint D hb⟩,band_disjoint D hc⟩

lemma zones_safe : Disjoint (zones D ∪ reserves D) (safe D) := by
  have he : Disjoint (exterior D) (safe D) := by
    simp only [safe, Set.disjoint_union_right]
    exact ⟨exterior_protected D,⟨(band_exterior D _).symm,(band_exterior D _).symm⟩,
      (band_exterior D _).symm⟩
  simp only [zones,strandArea,privateArea,reserves,Set.disjoint_union_left]
  exact ⟨⟨⟨safe_band D (by decide) (by decide) (by decide),
    safe_band D (by decide) (by decide) (by decide)⟩,
    he,safe_band D (by decide) (by decide) (by decide)⟩,
    safe_band D (by decide) (by decide) (by decide),safe_band D (by decide) (by decide) (by decide)⟩

lemma safe_base : Disjoint (safe D) (base D) := by
  simp only [safe,Set.disjoint_union_left]
  exact ⟨Finset.disjoint_coe.mpr (Layout.protected_disjoint D.shades),
    ⟨band_base D _,band_base D _⟩,band_base D _⟩

lemma exits_base : exitsArea D ⊆ base D := Set.iUnion_subset D.trees.contained

def reserved : Reserved G (exitsArea D) (Fin 411) where
  tree := D.trees.tree
  targets := D.trees.targets
  contained i := Set.subset_iUnion (fun j ↦ (D.trees.tree j).verts) i
  separate := D.trees.separate
  isTree := D.trees.isTree
  subcubic := D.trees.subcubic
  allowed := D.trees.allowed
  low := D.trees.low

def rank (x : V) := D.layout.levels.level x - 1

abbrev PatchIndex := ↥D.layout.levels.patches

def patch (i : PatchIndex D) : Set V := ↑i.val

lemma patch_count (i : PatchIndex D) (x : patch D i) :
    (((D.layout.patch.induce (patch D i)).neighborSet x).ncard =
      (offers D.layout.patch i.val x.val).card) ∧
    ((((D.layout.patch.induce (patch D i)).neighborSet x) ∩
      {y | y.val ∈ band D 6}).ncard =
        (offers D.layout.patch i.val x.val ∩ D.colors (named 6)).card) := by
  have he : Subtype.val '' ((D.layout.patch.induce (patch D i)).neighborSet x) =
      (↑(offers D.layout.patch i.val x.val) : Set V) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact mem_filter.mpr ⟨z.property,hz⟩
    · intro hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      exact ⟨⟨y,hy⟩,hz,rfl⟩
  constructor
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective,he,Set.ncard_coe_finset]
  · have hh : Subtype.val '' (((D.layout.patch.induce (patch D i)).neighborSet x) ∩
        {y | y.val ∈ band D 6}) =
        (↑(offers D.layout.patch i.val x.val ∩ D.colors (named 6)) : Set V) := by
      rw [coe_inter,← he]
      exact Set.image_inter_preimage _ _ _
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,hh,Set.ncard_coe_finset]

def regions : Regions G (band D 6) (band D 7) (rank D)
    (lastLevel D.factorSize (Nat.card V)) (PatchIndex D)
    ⌈γ*f⌉₊ f (Scales.order f) (beta k) where
  vertices := patch D
  graph i := D.layout.patch.induce (patch D i)
  edges _ _ _ h := D.layout.merged.sub h
  separate i j hn := Finset.disjoint_coe.mpr
    (D.layout.valid.disjoint i.property j.property (fun e ↦ hn (Subtype.ext e)))
  level := by
    intro i x hx y hy
    obtain ⟨_,j,_,_,hj⟩ := D.layout.valid.patches_ok _ i.property
    rw [rank,rank,hj x hx,hj y hy]
  order := by
    intro i x hx
    obtain ⟨_,j,_,hc,hj⟩ := D.layout.valid.patches_ok _ i.property
    rw [rank,hj x hx,patch,Set.ncard_coe_finset]
    exact hc
  lower := by
    intro i x
    rw [(patch_count D i x).1,← D.layout.merged.internal _ i.property _ x.property,← D.length]
    exact D.layout.merged.minDegree _ i.property _ x.property
  upper := by
    intro i x
    rw [(patch_count D i x).1,← D.layout.merged.internal _ i.property _ x.property]
    exact (D.layout.merged.maxDegree _).trans_eq D.degree
  patchFraction := by
    intro i x
    rw [(patch_count D i x).1,(patch_count D i x).2]
    exact D.patch_access i.property x.val x.property
  entries x := ↑(D.layout.levels.list x)
  valid := by
    intro x hx hn
    unfold rank at hx
    have hh := D.layout.valid.covered x (by omega)
    have hm := hh.resolve_right (fun ⟨W,hw,hx⟩ ↦ hn ⟨⟨W,hw⟩,hx⟩)
    rw [Set.ncard_coe_finset,hm,← D.length,band,← coe_inter,Set.ncard_coe_finset]
    refine ⟨le_rfl,?_,D.list_access x hm⟩
    intro y hy
    obtain ⟨ha,hb⟩ := D.layout.valid.list_adj x y hy
    exact ⟨ha,by unfold rank; have := (D.layout.valid.bounds y).1; omega⟩
  count := by
    intro y
    have hh : {x | y ∈ (↑(D.layout.levels.list x) : Set V)} =
        (↑(D.layout.levels.users y) : Set V) := by ext; simp
    rw [hh,Set.ncard_coe_finset]
    exact (D.layout.valid.load y).trans_eq D.degree

end

end Chvatal.Assembly
