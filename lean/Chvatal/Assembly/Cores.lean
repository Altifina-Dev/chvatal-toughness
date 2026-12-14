import Chvatal.Assembly.Regions
import Chvatal.Assembly.Sequence
import Chvatal.Cells.Module
import Chvatal.Strands.Complete.Module

/-!
# All cores in one module

Use their common vertex type both for activation and for the final
spaced cover. The factor is the disjoint union of the core factors.
The ambient graph is the full induced graph on this vertex set.
Independent sets expand in each core separately, so they also
expand in the full induced graph.
-/

namespace Chvatal.Assembly

open Finset SimpleGraph Modules
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)

open Join.Sample Rotations Cells

lemma sum_expansion {B : Type u} {Z : B → Type u} [Fintype B] [∀ i, Fintype (Z i)]
    {e : ∀ i, Z i ↪ V} {P : Set V} (h : Parts G e) (J : SimpleGraph V)
    (ht : ∀ i, Expands (J.comap (e i)) (e i ⁻¹' P) t) :
    Expands J P t := by
  intro I hi
  let D' := fun i ↦ (e i) ⁻¹' I
  let A (i : B) := ((e i) '' D' i).toFinite.toFinset
  let N (i : B) := ((e i) '' (e i ⁻¹' P ∩ neighbors (J.comap (e i)) (D' i))).toFinite.toFinset
  have hh (i : B) : t * (A i).card ≤ (N i).card := by
    have hj : (J.comap (e i)).IsIndepSet (D' i) := by
      apply (J.comap (e i)).isIndepSet_iff.mpr
      intro x hx y hy hne he
      exact J.isIndepSet_iff.mp hi hx hy ((e i).injective.ne hne) he
    have ha : (↑(A i) : Set V) = (e i) '' D' i := Set.Finite.coe_toFinset _
    have hn : (↑(N i) : Set V) = (e i) '' (e i ⁻¹' P ∩ neighbors (J.comap (e i)) (D' i)) :=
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
  have h₂ : (↑(univ.biUnion N) : Set V) ⊆ P ∩ neighbors J I := by
    intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    obtain ⟨y, ⟨hy, z, hz, he⟩, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact ⟨hy, e i z, hz, he⟩
  refine (Nat.mul_le_mul_left _ (h₁.trans card_biUnion_le)).trans ?_
  apply le_trans _ (Set.ncard_le_ncard h₂)
  rw [Set.ncard_coe_finset, card_biUnion hdis, mul_sum]
  exact sum_le_sum (fun i _ ↦ hh i)

abbrev Idx := ↥D.layout.modules

variable (i : Idx D)

abbrev Group := Vertices D.layout.modules i

abbrev Core := Vertices (D.layout.inside i).cores

abbrev Pool := Sigma (Core D i)

def localMap : Pool D i ↪ Group D i := place (D.layout.inside i).packed.disjoint

def hostMap : Group D i ↪ V := Function.Embedding.subtype i.val

def embed : Pool D i ↪ V := (localMap D i).trans (hostMap D i)

def host : SimpleGraph (Pool D i) := G.comap (embed D i)

def factors (j : ↥(D.layout.inside i).cores) : SimpleGraph (Core D i j) :=
  D.layout.coreFactor ⟨i,j⟩

def factor : SimpleGraph (Pool D i) := graphs (factors D i)

def shade (r : Fin 8) := (embed D i) ⁻¹' band D r

abbrev Contact := ↥(shade D i 4)

def contact : Contact D i ↪ Pool D i := Function.Embedding.subtype (shade D i 4)

lemma pool_nonempty : Nonempty (Pool D i) := by
  obtain ⟨j,hj⟩ := (D.layout.inside i).nonempty
  obtain ⟨x,hx⟩ := ((D.layout.inside i).packed.good j hj).2.1
  exact ⟨⟨⟨j,hj⟩,⟨x,hx⟩⟩⟩

lemma module_nonempty : Nonempty (Group D i) :=
  (D.layout.packed.good _ i.property).2.1.to_subtype

lemma modules_apart : Pairwise fun i j : Idx D ↦ Disjoint i.val j.val :=
  fun i j h ↦ D.layout.packed.disjoint i.property j.property (fun e ↦ h (Subtype.ext e))

lemma factor_le : factor D i ≤ host D i := by
  rintro x y ⟨j,u,v,h,rfl,rfl⟩
  exact (D.core_factor ⟨i,j⟩).1 h

lemma factor_degree (x : Pool D i) : ((factor D i).neighborSet x).ncard ≤ f :=
  (degree_graphs (F := factors D i) (fun j ↦ (D.core_factor ⟨i,j⟩).2) x).le

lemma shade_apart {a b : Fin 8} (h : a ≠ b) : Disjoint (shade D i a) (shade D i b) :=
  (band_disjoint D h).preimage _

lemma shade_part (j : ↥(D.layout.inside i).cores) (r : Fin 8) :
    (inc (Core D i) j) ⁻¹' shade D i r =
      (↑(part (inc D.layout.CoreVertex ⟨i,j⟩)
        (part D.layout.coreMap (D.colors (named r.castSucc)))) : Set (Core D i j)) := by
  ext x
  rw [mem_coe,mem_part,mem_part]
  rfl

lemma shade_expansion (r : Fin 8) : Expands (host D i) (shade D i r) t := by
  apply sum_expansion (graph_parts (factors D i))
  intro j
  rw [shade_part]
  exact expansion (D.core_expansion ⟨i,j⟩ (.inl r.castSucc))

lemma shade_degree (r : Fin 8) (x : Pool D i) :
    beta k * f ≤ ((shade D i r ∩ (factor D i).neighborSet x).ncard : ℝ) := by
  obtain ⟨j,x⟩ := x
  have hh := D.core_degrees ⟨i,j⟩ x (.inl r.castSucc)
  rw [Join.offers_card, show Modules.small (d := d) (.inl r.castSucc) = named r.castSucc from rfl,
    ← shade_part D i j r] at hh
  rw [Set.inter_comm,← Set.ncard_image_of_injective _ (inc (Core D i) j).injective] at hh
  rw [Set.inter_comm]
  apply le_trans hh
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨y,⟨hc,hy⟩,rfl⟩
  exact ⟨⟨j,x,y,hy,rfl,rfl⟩,hc⟩

lemma factor_sparse (S : Finset (Pool D i)) (hs : S.card ≤ D.size i ^ C) :
    (((factor D i).induce (↑S : Set (Pool D i))).edgeSet.ncard : ℝ) ≤ γ * f * S.card := by
  have hh : Cells.Universal (host D i) f (D.size i ^ C) γ := universal
    ((D.module_sparse i).choose_spec.2.2.2.restrict (localMap D i) (fun _ ↦ mem_univ _))
  simpa only [Set.ncard_coe_finset] using hh _ (factor_le D i) (factor_degree D i) S
    (by simpa only [Set.ncard_coe_finset] using hs)

abbrev Activation := Strands.Prepared (host D i) (factor D i)
  (shade D i 0) (shade D i 1) t (D.size i)

lemma activate (hs : Ready.{u} d k C t f q (D.size i) γ c) :
    Nonempty (Activation D i) :=
  hs.activate (factor_le D i) (shade_apart D i (by decide)) (shade_expansion D i _)
    (factor_degree D i) (shade_degree D i _) (shade_degree D i _) (factor_sparse D i)

def outer := (↑(D.layout.inModule i D.layout.marks) : Set (Group D i)) ∪
  ↑(D.layout.inModule i D.connectors)

def targets : Set (Group D i) := ↑(D.layout.inModule i (D.colors (named 5)))

def leafBound := (moduleScale (D.size i) : ℝ) ^ (0.00000001 : ℝ)

lemma outer_mem {x : Group D i} (hx : x ∈ outer D i) : x.val ∈ exterior D :=
  by
    rcases hx with h|h
    · have hh := (mem_filter.mp h).2
      exact .inl hh
    · have hh := (mem_filter.mp h).2
      exact .inr hh

lemma hostMap_sub : (G.induce i.val).map (hostMap D i) ≤ G := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

lemma localMap_sub : (host D i).map (localMap D i) ≤ G.induce i.val := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

lemma embed_sub : (host D i).map (embed D i) ≤ G := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

lemma activate_outer (P : Activation D i) :
    Disjoint (localMap D i '' P.U) (outer D i) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ hy
  exact Set.disjoint_left.mp (zones_apart D) (P.inside hx) (.inl (outer_mem D i hy))

structure Choices where
  plan : Activation D i
  Q : Set (Group D i)
  even : Even Q.ncard
  inside : Q ⊆ outer D i
  trees : PrivateTrees (G.induce i.val) Q (targets D i) (leafBound D i)
  rel : Contact D i → Contact D i → Prop
  refl : ∀ v, rel v v
  symm : ∀ ⦃v w⦄, rel v w → rel w v
  few : ∀ v, {w | rel v w}.ncard ≤ ⌊(D.size i : ℝ) ^ (0.0001 : ℝ)⌋₊
  matched : ∀ T : Set (Contact D i), Even T.ncard → (T.Pairwise fun v w ↦ ¬ rel v w) →
    (plan.positions.lift (localMap D i)).Matched (G.induce i.val) Q
      (fun v ↦ plan.atContact (contact D i v)) T

lemma choose_local (hs : Ready.{u} d k C t f q (D.size i) γ c) :
    Nonempty (Choices D i) := by
  classical
  let : Nonempty (Group D i) := module_nonempty D i
  obtain ⟨P⟩ := activate D i hs
  obtain ⟨Q,hq,hin,ht,rel,hr,hsym,hfew,hmat⟩ := hs.collect (D.moduleData i hs.fits)
    (P.positions.lift (localMap D i)) (fun v ↦ P.atContact (contact D i v))
    (fun j ↦ (activate_outer D i P).mono_left (Set.image_mono fun _ hx ↦ hx.1))
    (P.positions_load (contact D i))
  exact ⟨P,Q,hq,hin,ht,rel,hr,hsym,hfew,hmat⟩

end

end Chvatal.Assembly
