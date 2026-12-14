import Chvatal.Assembly.Cores
import Chvatal.Cells.Roots
import Chvatal.Cells.Transport
import Chvatal.Strands.Complete.RootGroups
import Chvatal.Strands.Complete.Union
import Chvatal.V49.Verification
import V49Collector

/- Chvatal.V49.Link -/
section

/-!
# Core vertices of one higher module

The disjoint sum of the core vertex types allows one plan for the
entire module. The factors contribute only edges inside the cores,
while the host on the sum retains every edge of the induced graph.
Both the module and its core sum inherit the same sparsity bound.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

abbrev Idx := ↥(hi P.reserves)

variable (i : Idx P)

abbrev Group := ↥i.val

abbrev Core := Vertices (P.reserves.host.higher.inside i).cores

abbrev Pool := Sigma (Core P i)

def localMap : Pool P i ↪ Group P i := place (P.reserves.host.higher.inside i).packed.disjoint

def hostMap : Group P i ↪ V := Function.Embedding.subtype i.val

def embed : Pool P i ↪ V := (localMap P i).trans (hostMap P i)

def host : SimpleGraph (Pool P i) := G.comap (embed P i)

def factors (j : ↥(P.reserves.host.higher.inside i).cores) : SimpleGraph (Core P i j) :=
  (P.reserves.host.higher.inside i).coreFactor j

def factor : SimpleGraph (Pool P i) := graphs (factors P i)

def shade (c : Colour) : Set (Pool P i) := (embed P i) ⁻¹' (↑(P.classes c) : Set V)

def level := (P.reserves.host.packed.sparse P.reserves.host.stages ⟨i.val,i.property.1⟩).choose

def m := Quant.width (level P i)

def s := Roots.scaleOf (m P i)

lemma level_eq (z : V) (hz : z ∈ i.val) : P.reserves.host.levels.level z = level P i :=
  (P.reserves.host.packed.sparse P.reserves.host.stages
    ⟨i.val,i.property.1⟩).choose_spec.2.2.1 z hz

lemma higher : 2 ≤ level P i := by
  obtain ⟨v,hv⟩ := (P.reserves.host.packed.good _ i.property.1).2.1
  exact (i.property.2 v hv).trans_eq (level_eq P i v hv)

lemma m_large : 10^(48*10^7) ≤ m P i := width_lower _

lemma s_large : t^60000 ≤ s P i := (Roots.scaleOf_bounds (m_large P i)).1

lemma s_pow : s P i ^ 400 ≤ m P i := by
  unfold s
  exact (Roots.scaleOf_bounds (m_large P i)).2

lemma module_nonempty : Nonempty (Group P i) :=
  (P.reserves.host.packed.good _ i.property.1).2.1.to_subtype

lemma pool_nonempty : Nonempty (Pool P i) := by
  obtain ⟨j,hj⟩ := (P.reserves.host.higher.inside i).nonempty
  obtain ⟨v,hv⟩ := ((P.reserves.host.higher.inside i).packed.good j hj).2.1
  exact ⟨⟨⟨j,hj⟩,⟨v,hv⟩⟩⟩

lemma module_sparse : Cells.Universal (G.induce i.val) f (m P i ^ 14) γ := by
  have hh := (P.reserves.host.packed.sparse P.reserves.host.stages
    ⟨i.val,i.property.1⟩).choose_spec.2.2.2 (higher P i)
  exact Assembly.universal (hh.restrict (hostMap P i)
    (fun z ↦ Set.mem_toFinset.mpr z.property))

lemma factor_le : factor P i ≤ host P i := by
  rintro _ _ ⟨j,u,v,h,rfl,rfl⟩
  exact (P.reserves.host.higher.inside i).coreSub j h

lemma factor_degree (v : Pool P i) : ((factor P i).neighborSet v).ncard ≤ f :=
  (degree_graphs (F := factors P i) (P.reserves.host.higher.inside i).coreRegular v).le

lemma factor_sparse (S : Finset (Pool P i)) (hs : S.card ≤ m P i ^ 14) :
    (((factor P i).induce (↑S : Set (Pool P i))).edgeSet.ncard : ℝ) ≤ γ * f * S.card := by
  have hh := (P.reserves.host.packed.sparse P.reserves.host.stages
    ⟨i.val,i.property.1⟩).choose_spec.2.2.2 (higher P i)
  have hu : Cells.Universal (host P i) f (m P i ^ 14) γ :=
    Assembly.universal (hh.restrict (embed P i)
      (fun z ↦ Set.mem_toFinset.mpr (localMap P i z).property))
  simpa only [Set.ncard_coe_finset] using hu _ (factor_le P i) (factor_degree P i) S
    (by simpa only [Set.ncard_coe_finset] using hs)

lemma hostMap_sub : (G.induce i.val).map (hostMap P i) ≤ G := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

lemma localMap_sub : (host P i).map (localMap P i) ≤ G.induce i.val := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

lemma embed_sub : (host P i).map (embed P i) ≤ G := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

abbrev Activation := Roots.Prepared (host P i) (factor P i) (shade P i .A)
  (shade P i .W) (m P i) (s P i)

end

end Chvatal.V49.Link

end

/- Chvatal.V49.LinkActivation -/
section

/-!
# One numerical strand plan on the sum of the cores

Each core contributes expansion into the same colour. Restricting
independent sets to the individual cores and adding their disjoint
neighbor sets suffices for expansion on the whole sum.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

def marks : Set (Group P i) :=
  ↑((P.reserves.host.higher.inside i).marks.image (inclusion (highReserve P.reserves i)))

def localClass (c : Colour) : Set (Group P i) := ↑(pull i.val (P.classes c))

lemma shade_apart {a b : Colour} (h : a ≠ b) : Disjoint (shade P i a) (shade P i b) :=
  (Finset.disjoint_coe.mpr (P.draw.disjoint h)).preimage _

lemma shade_part (j : ↥(P.reserves.host.higher.inside i).cores) (c : Colour) :
    (inc (Core P i) j) ⁻¹' shade P i c =
      (↑(Incidence.Plan.onCore i j (P.classes c)) : Set (Core P i j)) := by
  ext v
  rw [mem_coe,Incidence.Plan.onCore,pull,pull,mem_part,mem_part]
  rfl

lemma shade_expansion {c : Colour} (hc : c = .A ∨ c = .Af) :
    Rotations.Expands (host P i) (shade P i c) t := by
  apply Assembly.sum_expansion (graph_parts (factors P i))
  intro j
  rw [shade_part]
  exact Assembly.expansion (P.plan.core_expands P.draw i j hc)

lemma shade_degree {c : Colour} (hc : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf)
    (u : Pool P i) :
    β*f ≤ ((shade P i c ∩ (factor P i).neighborSet u).ncard : ℝ) := by
  obtain ⟨j,v⟩ := u
  have hh := P.plan.core_hit P.draw i j (.inl ⟨v,rfl⟩) (c := c) (by tauto)
  rw [factor_card ((P.reserves.host.higher.inside i).coreRegular j)] at hh
  have he (F : SimpleGraph ↥j.val) (T : Finset ↥j.val) :
      ShortTrees.offers F univ v ∩ T = ShortTrees.offers F T v := by
    ext; simp [ShortTrees.offers,and_comm]
  rw [he,Join.offers_card,← shade_part P i j c,Set.inter_comm,
    ← Set.ncard_image_of_injective _ (inc (Core P i) j).injective] at hh
  apply le_trans (hh.fraction hc).1
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨y,⟨hc,hy⟩,rfl⟩
  exact ⟨hc,⟨j,v,y,hy,rfl,rfl⟩⟩

theorem activate : Nonempty (Activation P i) :=
  Roots.strands (m_large P i) (factor_le P i) (shade_apart P i (by decide))
    (shade_expansion P i (.inl rfl)) (factor_degree P i)
    (shade_degree P i (by simp)) (shade_degree P i (by simp)) (factor_sparse P i)

variable (A : Activation P i)

def positions := A.plan.positions.lift (localMap P i)

def used := localMap P i '' A.plan.U

def tips := localMap P i '' Strands.tips A.plan.strands A.plan.U

lemma incidence (v : Group P i) :
    (((positions P i A).near v).ncard : ℝ) ≤ (s P i : ℝ)^(3.74:ℝ) := by
  by_cases hv : v ∈ Set.range (localMap P i)
  · obtain ⟨w,rfl⟩ := hv
    have hh : (positions P i A).near (localMap P i w) = A.plan.positions.near w := by
      ext z
      exact ⟨fun ⟨u,h,h'⟩ ↦ (localMap P i).injective h ▸ h',fun h ↦ ⟨w,rfl,h⟩⟩
    rw [hh]
    exact A.incidence w
  have hh : (positions P i A).near v = ∅ := Set.eq_empty_of_forall_notMem
    fun _ ⟨w,hw,_⟩ ↦ hv ⟨w,hw⟩
  rw [hh,Set.ncard_empty,Nat.cast_zero]
  positivity

lemma options (u : shade P i .A) :
    (s P i : ℝ)^(1.53:ℝ) ≤ (((positions P i A).possible u).ncard : ℝ) := by
  let e := Cells.Positions.imageEquiv (localMap P i) A.plan.U
  have he : (positions P i A).possible u = e '' A.plan.positions.possible u := by
    ext z
    change e.symm z ∈ A.plan.positions.possible u ↔ _
    exact ⟨fun h ↦ ⟨_,h,e.apply_symm_apply z⟩,by rintro ⟨w,hw,rfl⟩; simpa using hw⟩
  rw [he,Set.ncard_image_of_injective _ e.injective]
  exact A.options u

lemma away {Q : Set (Group P i)} (h : Disjoint (used P i A) Q) (j) :
    Disjoint ((positions P i A).strands j) Q :=
  h.mono_left (Set.image_mono fun _ hx ↦ hx.1)

lemma contact_load {E : Type*} [Finite E] (e : E ↪ Pool P i) (u : shade P i .A) :
    ({v | A.plan.atContact (e v) = u}.ncard : ℝ) ≤ (t:ℝ)^(1.085:ℝ) :=
  A.contact_load e u

end

end Chvatal.V49.Link

end

/- Chvatal.V49.LinkMatch -/
section

/-!
# Attaching an even contact set to the matched strands

All choices apply simultaneously to the entire core sum. The
contact injection can index all vertices of the sum or just a
specified subset. The chosen contacts must avoid both the fixed
vertices and the strands. This is automatic for the final colour.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

def outer := marks P i ∪ localClass P i .Z

lemma local_shade {v : Pool P i} {c : Colour} :
    localMap P i v ∈ localClass P i c ↔ v ∈ shade P i c := mem_part

lemma not_mark (v : Pool P i) : localMap P i v ∉ marks P i := by
  intro hv
  obtain ⟨z,_,he⟩ := mem_image.mp hv
  have hh : localMap P i v ∈ highReserve P.reserves i := he ▸ z.property
  obtain ⟨j,u⟩ := v
  exact ((P.reserves.host.higher.inside i).packed.good j.val j.property).1 u.property hh

lemma image_outer {c : Colour} (hc : c ≠ .Z) :
    Disjoint (localMap P i '' shade P i c) (outer P i) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v,hv,rfl⟩ (hm|hz)
  · exact not_mark P i v hm
  · exact Set.disjoint_left.mp (shade_apart P i hc) hv ((local_shade P i).mp hz)

variable (A : Activation P i)

lemma used_outer : Disjoint (used P i A) (outer P i) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v,hv,rfl⟩ hx
  rcases A.plan.inside hv with h|h
  · exact Set.disjoint_left.mp (image_outer P i (c := .A) (by decide)) ⟨v,h,rfl⟩ hx
  · exact Set.disjoint_left.mp (image_outer P i (c := .W) (by decide)) ⟨v,h,rfl⟩ hx

lemma final_away {Q : Set (Group P i)} (hq : Q ⊆ outer P i) :
    Disjoint (used P i A ∪ Q) (localMap P i '' shade P i .Cf) := by
  refine Set.disjoint_union_left.mpr ⟨?_,(image_outer P i (by decide)).symm.mono_left hq⟩
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
  obtain rfl : w = v := (localMap P i).injective he
  rcases A.plan.inside hv with h|h
  · exact Set.disjoint_left.mp (shade_apart P i (a := .A) (b := .Cf) (by decide)) h hw
  · exact Set.disjoint_left.mp (shade_apart P i (a := .W) (b := .Cf) (by decide)) h hw

variable {E : Type*} (e : E ↪ Pool P i) {Q : Set (Group P i)}

def pos (v : E) := A.plan.atContact (e v)

theorem matched_links {T : Set E}
    (h : (positions P i A).Matched (G.induce i.val) Q (pos P i A e) T)
    (sep : Disjoint (used P i A) Q)
    (apart : Disjoint (used P i A ∪ Q) ((localMap P i ∘ e) '' T)) :
    ∃ H, Strands.Links (G.induce i.val) (used P i A ∪ Q) (tips P i A ∪ Q)
      ((localMap P i ∘ e) '' T) H :=
  A.plan.links (localMap P i) e (localMap_sub P i) (factor_le P i) h sep apart

theorem links
    (hc : (positions P i A).Compatible (G.induce i.val) Q (pos P i A e)
      ⌊(m P i:ℝ)^(0.012:ℝ)⌋₊)
    (hq : Q ⊆ outer P i) :
    ∃ r : E → E → Prop, (∀ v, r v v) ∧ (∀ ⦃v w⦄, r v w → r w v) ∧
      (∀ v, {w | r v w}.ncard ≤ ⌊(m P i:ℝ)^(0.012:ℝ)⌋₊) ∧
      ∀ T : Set E, Even T.ncard → (T.Pairwise fun v w ↦ ¬ r v w) → e '' T ⊆ shade P i .Cf →
        ∃ H, Strands.Links (G.induce i.val) (used P i A ∪ Q) (tips P i A ∪ Q)
          ((localMap P i ∘ e) '' T) H := by
  obtain ⟨r,hr,hs,hfew,run⟩ := hc
  refine ⟨r,hr,hs,hfew,fun T he hp ht ↦ matched_links P i A e (run T he hp)
    ((used_outer P i A).mono_right hq) ?_⟩
  apply (final_away P i A hq).mono_right
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨e v,ht ⟨v,hv,rfl⟩,rfl⟩

end

end Chvatal.V49.Link

end

/- Chvatal.V49.LinkCollectBase -/
section

/-!
# Colour counts in the factor of a higher module

The private trees and the connectors use different classes of
the same colour assignment. The reserved marks are outside all
of these classes. The two counts use the lists of the whole module
factor, including vertices outside the cores.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

abbrev moduleFactor := P.reserves.host.higher.factor i

lemma marks_apart (c : Colour) : Disjoint (marks P i) (localClass P i c) := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hc
  have ha := (high_available P.reserves i v).mp (P.draw.subset c (mem_part.mp hc))
  obtain ⟨z,_,he⟩ := mem_image.mp hv
  exact ha (he ▸ z.property)

lemma classes_apart {a b : Colour} (h : a ≠ b) :
    Disjoint (localClass P i a) (localClass P i b) := by
  refine Set.disjoint_left.mpr ?_
  intro v ha hb
  exact disjoint_left.mp (P.draw.disjoint h) (mem_part.mp ha) (mem_part.mp hb)

lemma marks_count (v : Group P i) :
    βR*f ≤ ((marks P i ∩ (moduleFactor P i).neighborSet v).ncard : ℝ) ∧
    ((marks P i ∩ (moduleFactor P i).neighborSet v).ncard : ℝ) ≤ 1.549*f/k := by
  have h := (P.reserves.host.higher.inside i).degree v
  rw [Join.offers_card,Set.inter_comm] at h
  exact h

lemma module_count (v : Group P i) {c : Colour} (hc : c = .W' ∨ c = .Z) :
    ∃ n : ℕ, 995*f ≤ 1000*n ∧ n ≤ f ∧
      Colour.Hit c n (localClass P i c ∩ (moduleFactor P i).neighborSet v).ncard := by
  let S := (ShortTrees.offers (moduleFactor P i) univ v).image Subtype.val
  have hs : S ∈ highFactor P.reserves := ⟨i,_,⟨v,rfl⟩,rfl⟩
  obtain ⟨he,hm⟩ := high_many S hs
  have ht : (S,c) ∈ P.plan.tests := by
    rcases hc with rfl|rfl
    · exact P.plan.common (.inr hs) (.inl rfl)
    · exact P.plan.connectors hs
  refine ⟨_,hm,(card_le_card inter_subset_left).trans_eq he,?_⟩
  have hh := P.draw.rows _ _ ht
  have h (F : SimpleGraph ↥i.val) (T : Finset ↥i.val) :
      ShortTrees.offers F univ v ∩ T = ShortTrees.offers F T v := by
    ext; simp [ShortTrees.offers,and_comm]
  unfold S at hh
  rw [← pull_eq _ (P.classes c),h,Join.offers_card,Set.inter_comm] at hh
  exact hh

lemma targets_count (v : Group P i) :
    0.3*f ≤ ((localClass P i .W' ∩ (moduleFactor P i).neighborSet v).ncard : ℝ) ∧
    ((localClass P i .W' ∩ (moduleFactor P i).neighborSet v).ncard : ℝ) ≤ 0.306*f := by
  obtain ⟨_,hm,hr,h⟩ := module_count P i v (c := .W') (.inl rfl)
  obtain ⟨hl,hu⟩ := h.trees hm hr
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hl' hu'
  constructor <;> linarith only [hl',hu']

lemma connectors_count (v : Group P i) :
    0.05591*f ≤ ((localClass P i .Z ∩ (moduleFactor P i).neighborSet v).ncard : ℝ) ∧
    ((localClass P i .Z ∩ (moduleFactor P i).neighborSet v).ncard : ℝ) ≤ 0.05631*f := by
  obtain ⟨_,hm,hr,h⟩ := module_count P i v (c := .Z) (.inr rfl)
  obtain ⟨hl,hu⟩ := h.connectors hm hr
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hl' hu'
  constructor <;> linarith only [hl',hu']

end

end Chvatal.V49.Link

end

/- Chvatal.V49.LinkCollect -/
section

/-!
# Input to the collector in each higher module

The expansion and power bounds hold on marks inside the module
reserve. The induced graph on their image in the module is
isomorphic to that doubly induced graph.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

lemma collector_sparse : Cells.Universal (G.induce i.val) f (s P i ^ 100) γ := by
  have hh : s P i ^ 100 ≤ m P i ^ 14 := calc
    _ ≤ s P i ^ 400 := Nat.pow_le_pow_right (Roots.one_le (s_large P i)) (by decide)
    _ ≤ m P i := s_pow P i
    _ ≤ _ := Nat.le_self_pow (by decide) _
  exact fun H hH hd X hX ↦ module_sparse P i H hH hd X (hX.trans hh)

theorem collector_data :
    ∃ F, Collector.Data F (G.induce i.val) (marks P i) (localClass P i .W')
      (localClass P i .Z) (s P i) ((k:ℝ)^17) := by
  let X := highReserve P.reserves i
  let M := (P.reserves.host.higher.inside i).marks
  let e := (inclusion M).trans (inclusion X)
  have he : Set.range e = marks P i := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_image.mpr ⟨z.val,z.property,rfl⟩
    · intro hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨g⟩ := Assembly.image_iso (H := G.induce i.val) e _ he
  refine ⟨moduleFactor P i,P.reserves.host.higher.sub i,
    fun v ↦ (P.reserves.host.higher.degree i v).le,marks_apart P i _,
    Set.disjoint_union_left.mpr ⟨marks_apart P i _,classes_apart P i (by decide)⟩,
    marks_count P i,targets_count P i,connectors_count P i,collector_sparse P i,
    Assembly.power_iso g (P.reserves.host.higher.inside i).power,?_⟩
  exact Assembly.expansion_iso g (inherited (P.reserves.host.higher.inside i).expand)

end

end Chvatal.V49.Link

end

/- Chvatal.V49.Collector.Together -/
section

/-!
# Joining the contributions from all higher modules

Record the vertices before forming the final cover. Once the cover
specifies the contacts, lift the local graphs back to the original
vertex set. Their supports lie in disjoint modules.
-/

namespace Chvatal.V49.Link

open Quant SimpleGraph
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

abbrev Contact := ↥(shade P i .Cf)

def contactSet (T : Set (Contact P i)) :=
  embed P i '' (Subtype.val '' T)

lemma sub_host : (G.induce i.val).map (hostMap P i) ≤ G := by
  intro x y he
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact h

structure Choices where
  plan : Activation P i
  roots : Set (Group P i)
  even : Even roots.ncard
  inside : roots ⊆ outer P i
  priv : Cells.PrivateTrees (G.induce i.val) roots (localClass P i .W')
    ((s P i:ℝ)^(0.0001:ℝ))
  rel : Contact P i → Contact P i → Prop
  refl : ∀ v, rel v v
  symm : ∀ ⦃v w⦄, rel v w → rel w v
  few : ∀ v, {w | rel v w}.ncard ≤ ⌊(m P i:ℝ)^(0.012:ℝ)⌋₊
  run : ∀ T : Set (Contact P i), Even T.ncard → (T.Pairwise fun v w ↦ ¬ rel v w) →
    ∃ H, Strands.Links G (hostMap P i '' (used P i plan ∪ roots))
      (hostMap P i '' (tips P i plan ∪ roots)) (contactSet P i T) H

theorem together (C : ∀ i, Choices P i) (T : ∀ i, Set (Contact P i))
    (ok : ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun v w ↦ ¬ (C i).rel v w) :
    ∃ H, Strands.Links G (⋃ i, hostMap P i '' (used P i (C i).plan ∪ (C i).roots))
      (⋃ i, hostMap P i '' (tips P i (C i).plan ∪ (C i).roots))
      (⋃ i, contactSet P i (T i)) H := by
  choose H h using fun i ↦ (C i).run _ (ok i).1 (ok i).2
  refine ⟨⨆ i, H i, Strands.Links.union h ?_⟩
  have sub (j) : hostMap P j '' (used P j (C j).plan ∪ (C j).roots) ∪
      contactSet P j (T j) ⊆ j.val := by
    rintro _ (⟨z,_,rfl⟩|⟨z,_,rfl⟩)
    · exact z.property
    · exact (localMap P j z).property
  intro j k hne
  exact (P.reserves.host.packed.disjoint j.property.1 k.property.1
    (fun he ↦ hne (Subtype.ext he))).mono (sub j) (sub k)

end

end Chvatal.V49.Link

end

/- Chvatal.V49.Collector.Choose -/
section

/-! # The common choices in one higher module -/

namespace Chvatal.V49.Link

open Quant SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

theorem choices : Nonempty (Choices P i) := by
  let _ := module_nonempty P i
  obtain ⟨A⟩ := activate P i
  obtain ⟨F,hF⟩ := collector_data P i
  let e : Contact P i ↪ Pool P i := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨Q,he,hq,ht,hc⟩ := Collector.collect hF (s_large P i) (s_pow P i)
    (by norm_num [k]) (by norm_num [k]) (positions P i A)
    (options P i A) (incidence P i A) (away P i A (used_outer P i A))
    (pos P i A e) (contact_load P i A e)
  obtain ⟨r,hr,hs,hfew,run⟩ := links P i A e hc hq
  refine ⟨⟨A,Q,he,hq,ht,r,hr,hs,hfew,?_⟩⟩
  intro T he hp
  obtain ⟨H,h⟩ := run T he hp (by rintro _ ⟨z,_,rfl⟩; exact z.property)
  have hh := h.map _ (sub_host P i)
  rw [Set.image_image] at hh
  unfold contactSet
  rw [Set.image_image]
  exact ⟨_,hh⟩

end Chvatal.V49.Link

end

/- Chvatal.V49.Assembly.Regions -/
section

/-!
# Where the trees at the roots can lie

A tree at an old strand end lies in A or W. A private tree at a
mark or connector can also use W'. Among reserve vertices only
the marks may be used. The remaining reserve vertices must stay
available for the initial paths.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules Incidence
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

def strandZone : Set V := (↑(P.classes .A) : Set V) ∪ ↑(P.classes .W)

def markedZone : Set V :=
  (↑P.reserveParents : Set V) \ (↑P.freeReserve : Set V)

def privateZone : Set V := (P.markedZone ∪ (↑(P.classes .Z) : Set V)) ∪ ↑(P.classes .W')

def rootZone : Set V := P.strandZone ∪ P.privateZone

lemma class_marks (c : Colour) : Disjoint (↑(P.classes c) : Set V) P.markedZone := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hm
  have ha := P.draw.subset c hv
  rcases mem_union.mp hm.1 with h|h
  · obtain ⟨i,z,hz,rfl⟩ := mem_gather.mp h
    exact (low_available P.reserves i z).mp ha hz
  · obtain ⟨i,z,hz,rfl⟩ := mem_gather.mp h
    exact (high_available P.reserves i z).mp ha hz

lemma class_protected (c : Colour) (h : c ≠ .A₀ ∧ c ≠ .A₀' ∧ c ≠ .A₀'') :
    Disjoint (↑(P.classes c) : Set V) (↑P.protectedSet : Set V) :=
  disjoint_coe.mpr (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨P.draw.disjoint h.1,P.draw.disjoint h.2.1⟩,
      P.draw.disjoint h.2.2⟩,P.class_free c⟩)

lemma strand_private : Disjoint P.strandZone P.privateZone := by
  have h (c : Colour) (hz : c ≠ .Z ∧ c ≠ .W') :
      Disjoint (↑(P.classes c) : Set V) P.privateZone :=
    disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr ⟨P.class_marks c,
      disjoint_coe.mpr (P.draw.disjoint hz.1)⟩,disjoint_coe.mpr (P.draw.disjoint hz.2)⟩
  exact disjoint_sup_left.mpr ⟨h .A (by decide),h .W (by decide)⟩

lemma class_roots (c : Colour) (h : c ≠ .A ∧ c ≠ .W ∧ c ≠ .Z ∧ c ≠ .W') :
    Disjoint (↑(P.classes c) : Set V) P.rootZone :=
  disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
      ⟨disjoint_coe.mpr (P.draw.disjoint h.1),disjoint_coe.mpr (P.draw.disjoint h.2.1)⟩,
    disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr ⟨P.class_marks c,
      disjoint_coe.mpr (P.draw.disjoint h.2.2.1)⟩,disjoint_coe.mpr (P.draw.disjoint h.2.2.2)⟩⟩

lemma roots_switch : Disjoint P.rootZone P.switchZone :=
  (disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨P.class_roots .neg (by decide),
    P.class_roots .pos (by decide)⟩,P.class_roots .S₂ (by decide)⟩).symm

lemma roots_cover : Disjoint P.rootZone P.coverClasses := by
  have he : Disjoint (↑P.freeReserve : Set V) P.rootZone :=
    disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
      ⟨disjoint_coe.mpr (P.class_free _).symm,disjoint_coe.mpr (P.class_free _).symm⟩,
      disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
        ⟨Set.disjoint_sdiff_right,disjoint_coe.mpr (P.class_free _).symm⟩,
        disjoint_coe.mpr (P.class_free _).symm⟩⟩
  rw [coverClasses,protectedSet,coe_union,coe_union,coe_union]
  exact (disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr
    ⟨disjoint_sup_left.mpr ⟨P.class_roots _ (by decide),P.class_roots _ (by decide)⟩,
      P.class_roots _ (by decide)⟩,he⟩,disjoint_sup_left.mpr
    ⟨disjoint_sup_left.mpr ⟨P.class_roots _ (by decide),P.class_roots _ (by decide)⟩,
    P.class_roots _ (by decide)⟩⟩).symm

lemma roots_host : Disjoint P.rootZone (↑P.reserves.host.selected : Set V) := by
  have he : Disjoint P.markedZone (↑P.reserves.host.selected : Set V) := by
    refine Set.disjoint_left.mpr ?_
    intro v hv hw
    rcases mem_union.mp hv.1 with h|h
    · obtain ⟨i,z,_,rfl⟩ := mem_gather.mp h
      exact (P.reserves.host.packed.good _ i.property.1).1 z.property hw
    · obtain ⟨i,z,_,rfl⟩ := mem_gather.mp h
      exact (P.reserves.host.packed.good _ i.property.1).1 z.property hw
  exact disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨disjoint_coe.mpr (P.class_host _),
    disjoint_coe.mpr (P.class_host _)⟩,disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr
    ⟨he,disjoint_coe.mpr (P.class_host _)⟩,disjoint_coe.mpr (P.class_host _)⟩⟩

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Assembly.Family -/
section

/-!
# Taking all root trees at once

Each module contributes a nonempty family of even size. The family
comes with its occupied vertices U and its root set O. A root tree
meets U only in its root. Module disjointness preserves this condition
and the disjointness of the trees in the combined family.
-/

namespace Chvatal.V49.Quant.Prepared

open SimpleGraph
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

structure RootBatch (D U O : Set V) where
  Index : Type u
  finite : Fintype Index
  positive : Nonempty Index
  even : Even (Nat.card Index)
  level : ℕ
  bound : level < lastLevel (Nat.card V)
  tree : Index → Access.Rooted G
  separate : Pairwise fun i j ↦ Disjoint (tree i).tree.verts (tree j).tree.verts
  sub : U ⊆ D ∩ P.rootZone
  inside : ∀ i, (tree i).tree.verts ⊆ D ∩ P.rootZone
  meets : ∀ i, (tree i).tree.verts ∩ U ⊆ {(tree i).root.val}
  roots : Set.range (fun i ↦ (tree i).root.val) = O
  rank : ∀ v ∈ D, P.rank v = level
  first : level = 0 → ∀ i, (tree i).leaves ⊆ (↑(P.classes .W') : Set V) ∧
    Λ ≤ (tree i).leaves.ncard
  later : 1 ≤ level → ∀ i, Supply.n level ≤ (tree i).leaves.ncard

namespace TreesAndPaths

variable {P} (T : P.TreesAndPaths)

theorem combine {J : Type u} [Fintype J] [Nonempty J] {D U O : J → Set V}
    (hd : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (L : ∀ i, P.RootBatch (D i) (U i) (O i)) :
    ∃ (I : Type u) (r : I → V) (M : Access.Prepared G r T.area) (R : Set V),
      Disjoint (⋃ i, U i) R ∧ Set.range r = ⋃ i, O i ∧
      M.remaining = ((⋃ i, U i) ∪ R) \ (⋃ i, O i) ∧
      P.rest T.forest ⊆ R ∧ P.coverClasses ⊆ R := by
  let : ∀ i, Fintype (L i).Index := fun i ↦ (L i).finite
  let I := Σ i, (L i).Index
  let W (a : I) := (L a.1).tree a.2
  let lev (a : I) := (L a.1).level
  let j := Classical.arbitrary J
  let : Nonempty I := ⟨j,(L j).positive.some⟩
  have even : Even (Nat.card I) := by
    unfold I
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma,even_iff_two_dvd]
    refine Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp ?_
    rw [← Nat.card_eq_fintype_card]
    exact (L i).even
  have inside (a : I) : (W a).tree.verts ⊆ D a.1 ∩ P.rootZone := (L _).inside _
  have sub : (⋃ i, U i) ⊆ P.rootZone :=
    Set.iUnion_subset fun i ↦ fun _ h ↦ ((L i).sub h).2
  have sep : Pairwise fun a b ↦ Disjoint (W a).tree.verts (W b).tree.verts := by
    rintro ⟨i,a⟩ ⟨k,b⟩ hn
    by_cases h : i = k
    · subst k
      exact (L i).separate (fun he ↦ hn (congrArg (Sigma.mk i) he))
    exact (hd h).mono (fun _ hz ↦ ((L i).inside a hz).1) (fun _ hz ↦ ((L k).inside b hz).1)
  have region (a : I) : (W a).tree.verts ⊆ P.rootZone := fun _ h ↦ (inside a h).2
  have meet (a : I) : (W a).tree.verts ∩ (⋃ i, U i) ⊆ {(W a).root.val} := by
    rintro v ⟨hv,hu⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    have e : i = a.1 := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) ((L i).sub hi).1 (inside a hv).1
    exact (L _).meets _ ⟨hv,e ▸ hi⟩
  have roots : Set.range (fun a ↦ (W a).root.val) = ⋃ i, O i := by
    ext v
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.1,by rw [← (L a.1).roots]; exact ⟨a.2,rfl⟩⟩
    · rintro ⟨i,hi⟩
      rw [← (L i).roots] at hi
      obtain ⟨a,rfl⟩ := hi
      exact ⟨⟨i,a⟩,rfl⟩
  obtain ⟨C,M,he,hr⟩ := T.accesses W lev (fun a h ↦ ((L _).first h a.2).1)
    (fun a ↦ P.roots_switch.mono_left (region a)) sep
    (fun a v h ↦ (L a.1).rank v (inside a h.1).1) (fun a ↦ (L a.1).bound)
    (fun a h ↦ ((L _).first h a.2).2) (fun a h ↦ (L _).later h a.2)
    (fun a ↦ P.roots_host.mono_left (region a)) even
  obtain ⟨R,ha,hm,hb,hc⟩ := T.safe_remainder C M he hr
    ((disjoint_sup_right.mpr ⟨P.roots_switch,P.roots_host⟩).mono_left sub)
    meet (P.roots_cover.mono_left sub) (fun a ↦ P.roots_cover.mono_left (region a))
  rw [roots] at hm
  exact ⟨I,_,M,R,ha,roots,hm,hb,hc⟩

end TreesAndPaths

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Assembly.First -/
section

/-!
# Lifting the first-level stars

The roots are exactly the vertices in the reserve of the module.
The images of the leaves still lie in W'. No other vertex of a
star is a root, since the trees through different roots are disjoint.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Modules Incidence Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

abbrev First := ↥(lo P.reserves)

def lowQ (i : P.First) : Set V :=
  Subtype.val '' (↑(lowReserve P.reserves i) : Set ↥i.val)

def firstRoots : Set V := ⋃ i, P.lowQ i

lemma lowQ_sub (i : P.First) : P.lowQ i ⊆ i.val ∩ P.rootZone := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z.property,.inr (.inl (.inl ⟨mem_union_left _
    (mem_gather.mpr ⟨i,z,hz,rfl⟩),?_⟩))⟩
  intro h
  obtain ⟨j,w,_,he⟩ := mem_gather.mp h
  have hn : i.val ≠ j.val := fun e ↦ Set.disjoint_left.mp
    P.reserves.host.packed.split_levels.2 i.property (e.symm ▸ j.property)
  exact Set.disjoint_left.mp
    (P.reserves.host.packed.disjoint i.property.1 j.property.1 hn) z.property (he ▸ w.property)

theorem first_batch (i : P.First) : Nonempty (P.RootBatch i.val (P.lowQ i) (P.lowQ i)) := by
  let A := (↑(lowReserve P.reserves i) : Set ↥i.val)
  let e : G.induce i.val →g G := (Embedding.induce i.val).toHom
  have he : Function.Injective e := Subtype.val_injective
  obtain ⟨B,hb,hs,hsub,hl⟩ := P.stars i
  let W (a : A) := Cells.liftTree e he (B a)
  have hr (a : A) : (W a).root.val = a.val.val := congrArg e (hb a)
  have hd : Pairwise fun a b ↦ Disjoint (W a).tree.verts (W b).tree.verts := by
    intro a b hn
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h⟩
    exact Set.disjoint_left.mp (hs hn) hz (he h ▸ hw)
  have h := P.reserves.first.inside i
  have ha : Nonempty A := by
    obtain ⟨a,ha⟩ := card_pos.mp h.positive
    exact ⟨a,ha⟩
  have hev : Even (Nat.card A) := by
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
    exact h.even
  refine ⟨⟨A,inferInstance,ha,hev,0,(level_spec _).1,W,hd,P.lowQ_sub i,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro a _ ⟨z,hz,rfl⟩
    refine ⟨z.property,?_⟩
    rcases hsub a hz with rfl|hw
    · exact (P.lowQ_sub i ⟨a.val,a.property,rfl⟩).2
    · exact .inr (.inr (mem_part.mp hw))
  · rintro a v ⟨hv,⟨w,hw,rfl⟩⟩
    let b : A := ⟨w,hw⟩
    have hh : w.val ∈ (W b).tree.verts := hr b ▸ (W b).root.property
    have hba : b = a := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) hh hv
    change w.val = (W a).root.val
    rw [← hba,hr]
  · ext v
    exact ⟨by rintro ⟨a,rfl⟩; exact ⟨a.val,a.property,(hr a).symm⟩,
      by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,hr _⟩⟩
  · intro v hv
    rw [rank,i.property.2 v hv]
  · intro _ a
    unfold W
    rw [Cells.liftTree_leaves,Set.ncard_image_of_injective _ he,(hl a).2]
    refine ⟨?_,le_rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    exact mem_part.mp ((hl a).1 hz)
  · intro hn
    omega

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Mix.First -/
section

/-!
# First-level modules in the remaining cover

The first-level reserve has even order and induces a two-tough
graph. Every remaining independent set in its module has at least
four times its size in neighbors in that reserve.
-/

namespace Chvatal.V49.Quant.Prepared

open SimpleGraph Incidence
open scoped Classical

variable {V W : Type*}

private lemma transport_tough {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (e : G ≃g H) (h : Tough G t) : Tough H t := by
  intro S hs
  let T := e ⁻¹' S
  let φ : G.induce Tᶜ ≃g H.induce Sᶜ := {
    toFun := fun x ↦ ⟨e x.val,x.property⟩
    invFun := fun y ↦ ⟨e.symm y.val,by
      change e (e.symm y.val) ∉ S
      rw [e.apply_symm_apply]
      exact y.property⟩
    left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
    map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  have hc := Nat.card_congr φ.connectedComponentEquiv
  have ht : T.ncard = S.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective,Set.image_preimage_eq _ e.surjective]
  rw [← hc] at hs ⊢
  exact (h T hs).trans_eq ht

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : P.First)

lemma lowQ_even : Even (P.lowQ i).ncard := by
  rw [lowQ,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  exact (P.reserves.first.inside i).even

lemma lowQ_tough : Tough (G.induce (P.lowQ i)) 2 := by
  let E := (↑(lowReserve P.reserves i) : Set ↥i.val)
  let e : E ↪ V := (Function.Embedding.subtype E).trans (Function.Embedding.subtype i.val)
  have he : Set.range e = P.lowQ i := by
    ext v
    exact ⟨by rintro ⟨z,rfl⟩; exact ⟨z.val,z.property,rfl⟩,
      by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩⟩
  obtain ⟨φ⟩ := Assembly.image_iso (H := G) e (P.lowQ i) he
  exact transport_tough φ (P.reserves.first.inside i).tough

lemma lowQ_expands {Y : Set V} (hy : Y ⊆ i.val) : V49.First.Expands G Y (P.lowQ i) := by
  intro I hi hind
  let X : Set ↥i.val := Subtype.val ⁻¹' I
  have hI : Subtype.val '' X = I := by
    ext v
    exact ⟨by rintro ⟨z,hz,rfl⟩; exact hz,fun hv ↦ ⟨⟨v,hy (hi hv)⟩,hv,rfl⟩⟩
  have hX : (G.induce i.val).IsIndepSet X := by
    intro v hv w hw hne hadj
    exact hind hv hw (Subtype.val_injective.ne hne) hadj
  have hx : X.ncard = I.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,hI]
  rw [← hx]
  have hh := Assembly.expansion (P.reserves.first.inside i).expansion X hX
  refine hh.trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
  rintro z ⟨hz,w,hw,hadj⟩
  exact ⟨⟨z,hz,rfl⟩,w.val,hw,hadj⟩

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Collector.LayerCoverBase -/
section

/-!
# Spaced covers on a remaining part of a block

Retain every vertex of the three target sets. Passing to the
remaining graph preserves expansion into the first set and both
the lower and upper degree estimates needed for the triples.
-/

namespace Chvatal.V49.Link

open Quant SimpleGraph LocalHall
open scoped Classical

noncomputable section

universe u

variable {V W : Type u}

def contactMap (D C : Set W) : target D C ↪ C where
  toFun x := ⟨x.val.val,x.property⟩
  inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : C ↦ z.val) h))

theorem restricted_block [Fintype W] {G : SimpleGraph V} (e : W ↪ V)
    {F : SimpleGraph W} {A B C D : Set W} {n : ℕ} (hn : t^1000 ≤ n)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hle : F ≤ G.comap e) (he : Rotations.Expands (G.comap e) A t)
    (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hb : ∀ x, β * (f : ℝ) ≤ (B ∩ F.neighborSet x).ncard)
    (hb' : ∀ x, ((B ∩ F.neighborSet x).ncard : ℝ) ≤ (1/20 : ℝ) * f)
    (hc : ∀ x, (1/10 : ℝ) * f ≤ ((C ∩ F.neighborSet x).ncard : ℝ))
    (hs : ∀ S : Finset W, S.card ≤ n^14 →
      ((F.induce (↑S : Set W)).edgeSet.ncard : ℝ) ≤ γ * f * S.card)
    (rel : C → C → Prop) (hrefl : ∀ v, rel v v) (hsym : ∀ ⦃v w⦄, rel v w → rel w v)
    (hrel : ∀ v, {w | rel v w}.ncard ≤ ⌊(n:ℝ)^(0.012:ℝ)⌋₊)
    (hA : A ⊆ D) (hB : B ⊆ D) (hC : C ⊆ D) :
    Assembly.BlockCover G ((Function.Embedding.subtype D).trans e)
      (target D A) (target D B) (target D C)
      (fun x y ↦ rel (contactMap D C x) (contactMap D C y)) := by
  intro P d hp
  have hd {X Y : Set W} (h : Disjoint X Y) : Disjoint (target D X) (target D Y) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp h hx hy
  refine Fast.spaced (J := (G.comap e).induce D) (F := F.induce D)
    hn le_rfl (hd hab) (hd hac) (hd hbc) (fun _ _ h ↦ hle h)
    (restrict_expansion he hA)
    (fun x ↦ (restrict_degree _).trans (hdeg _))
    (fun x ↦ (hl _).trans (Nat.cast_le.mpr (restrict_lower hA x)))
    (fun x ↦ (hb _).trans (Nat.cast_le.mpr (restrict_lower hB x)))
    ?_ (fun x ↦ (hc _).trans (Nat.cast_le.mpr (restrict_lower hC x)))
    (restrict_sparse hs) hp _ (fun x ↦ hrefl _) (fun _ _ h ↦ hsym h) ?_
  · intro x
    refine le_trans (Nat.cast_le.mpr ?_) (hb' x.val)
    exact Set.ncard_le_ncard_of_injOn Subtype.val
      (fun _ hy ↦ ⟨hy.1,hy.2⟩) Subtype.val_injective.injOn
  · intro x
    have hu := Set.ncard_le_ncard_of_injOn (contactMap D C)
      (s := {y | rel (contactMap D C x) (contactMap D C y)})
      (t := {z | rel (contactMap D C x) z}) (fun _ hy ↦ hy) (contactMap D C).injective.injOn
    have hn' : 1 ≤ n := (pow_pos (by decide : 0 < t) 1000).trans_le hn
    have hm : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    exact (Nat.cast_le.mpr (hu.trans (hrel _))).trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)))

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (R : Set V) (i : Idx P)

def rest := (embed P i) ⁻¹' R

def includeRest : rest P R i ↪ V :=
  (Function.Embedding.subtype (rest P R i)).trans (embed P i)

def tint (c : Colour) := target (rest P R i) (shade P i c)

def toContact : tint P R i .Cf ↪ shade P i .Cf := contactMap _ _

lemma tint_apart {a b : Colour} (hne : a ≠ b) :
    Disjoint (tint P R i a) (tint P R i b) := by
  refine Set.disjoint_left.mpr fun _ hx hy ↦ ?_
  exact Finset.disjoint_left.mp (P.draw.disjoint hne) hx hy

end

end Chvatal.V49.Link

end

/- Chvatal.V49.LinkDegree -/
section

/-!
# Exact final-cover degrees on the sum of the cores

All neighbours of a vertex in the sum of the factors belong to
its own core. Thus the original colour tests supply upper as well
as lower bounds for the next cover.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

lemma shade_hit {c : Colour} (hc : c = .A ∨ c = .W ∨ c = .Af ∨ c = .Bf ∨ c = .Cf ∨ c = .A₀')
    (u : Pool P i) : Colour.Hit c f (shade P i c ∩ (factor P i).neighborSet u).ncard := by
  obtain ⟨j,v⟩ := u
  have hh := P.plan.core_hit P.draw i j (.inl ⟨v,rfl⟩) hc
  rw [factor_card ((P.reserves.host.higher.inside i).coreRegular j)] at hh
  have he (F : SimpleGraph ↥j.val) (T : Finset ↥j.val) :
      ShortTrees.offers F univ v ∩ T = ShortTrees.offers F T v := by
    ext; simp [ShortTrees.offers,and_comm]
  rw [he,Join.offers_card,← shade_part P i j c,Set.inter_comm,
    ← Set.ncard_image_of_injective _ (inc (Core P i) j).injective] at hh
  have eq : inc (Core P i) j '' ((inc (Core P i) j ⁻¹' shade P i c) ∩
      (factors P i j).neighborSet v) =
      shade P i c ∩ (factor P i).neighborSet ⟨j,v⟩ := by
    ext z
    constructor
    · rintro ⟨y,⟨hc,hy⟩,rfl⟩
      exact ⟨hc,⟨j,v,y,hy,rfl,rfl⟩⟩
    · rintro ⟨hz,k,a,b,hab,ha,rfl⟩
      have hkj : k = j := congrArg Sigma.fst ha
      subst k
      have hav := (inc (Core P i) j).injective (show inc (Core P i) j a = inc (Core P i) j v from ha)
      subst a
      exact ⟨b,⟨hz,hab⟩,rfl⟩
  rw [← eq]
  exact hh

lemma shade_degree_upper (u : Pool P i) :
    ((shade P i .Bf ∩ (factor P i).neighborSet u).ncard : ℝ) ≤ (1/20 : ℝ) * f := by
  have hh := ((shade_hit P i (c := .Bf) (by simp) u).cover (by simp)).2
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

lemma shade_final (u : Pool P i) :
    (1/10 : ℝ) * f ≤ ((shade P i .Cf ∩ (factor P i).neighborSet u).ncard : ℝ) := by
  have hh := (shade_hit P i (c := .Cf) (by simp) u).final_cover.1
  exact (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans hh

end

end Chvatal.V49.Link

end

/- Chvatal.V49.Collector.LayerCover -/
section

/-!
# A block cover for the higher cores in a module

Use the numerical factor and the three colours assigned earlier.
The prescribed matching is supplied only when this block is reached.
-/

namespace Chvatal.V49.Link

open Quant SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (R : Set V) (i : Idx P)

theorem block (rel : shade P i .Cf → shade P i .Cf → Prop)
    (hrefl : ∀ v, rel v v) (hsym : ∀ ⦃v w⦄, rel v w → rel w v)
    (hrel : ∀ v, {w | rel v w}.ncard ≤ ⌊(m P i:ℝ)^(0.012:ℝ)⌋₊)
    (hA : shade P i .Af ⊆ rest P R i) (hB : shade P i .Bf ⊆ rest P R i)
    (hC : shade P i .Cf ⊆ rest P R i) :
    Assembly.BlockCover G (includeRest P R i)
      (tint P R i .Af) (tint P R i .Bf) (tint P R i .Cf)
      (fun x y ↦ rel (toContact P R i x) (toContact P R i y)) := by
  have hn : t^1000 ≤ m P i :=
    (Roots.quota_lower (s_large P i)).trans (Roots.scale_power (s_large P i) (s_pow P i) (by decide))
  exact restricted_block (embed P i) hn
    (shade_apart P i (by decide)) (shade_apart P i (by decide)) (shade_apart P i (by decide))
    (factor_le P i) (shade_expansion P i (.inr rfl)) (factor_degree P i)
    (shade_degree P i (by simp)) (shade_degree P i (by simp)) (shade_degree_upper P i)
    (shade_final P i) (factor_sparse P i) rel hrefl hsym hrel hA hB hC

end Chvatal.V49.Link

end

/- Chvatal.V49.Assembly.Core -/
section

/-!
# The three surviving colours in the higher cores

All three classes are available on every core in the remainder.
An initial path end lies in the protected set and hence in none
of these classes.
-/

namespace Chvatal.V49.Link

open Quant SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (R : Set V) (i : Idx P)

lemma surviving (hs : P.coverClasses ⊆ R) :
    shade P i .Af ⊆ rest P R i ∧ shade P i .Bf ⊆ rest P R i ∧ shade P i .Cf ⊆ rest P R i :=
  ⟨fun _ h ↦ hs (.inr (.inl (.inl h))),fun _ h ↦ hs (.inr (.inl (.inr h))),
    fun _ h ↦ hs (.inr (.inr h))⟩

lemma protected_apart :
    Disjoint (↑P.protectedSet : Set V)
      (includeRest P R i '' (tint P R i .Af ∪ tint P R i .Bf ∪ tint P R i .Cf)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ h ⟨v,(hv|hv)|hv,rfl⟩
  · exact Set.disjoint_left.mp (P.class_protected .Af (by decide)) hv h
  · exact Set.disjoint_left.mp (P.class_protected .Bf (by decide)) hv h
  · exact Set.disjoint_left.mp (P.class_protected .Cf (by decide)) hv h

theorem block_of_cover (hs : P.coverClasses ⊆ R)
    (rel : shade P i .Cf → shade P i .Cf → Prop)
    (hrefl : ∀ v, rel v v) (hsym : ∀ ⦃v w⦄, rel v w → rel w v)
    (hrel : ∀ v, {w | rel v w}.ncard ≤ ⌊(m P i:ℝ)^(0.012:ℝ)⌋₊) :
    Assembly.BlockCover G (includeRest P R i)
      (tint P R i .Af) (tint P R i .Bf) (tint P R i .Cf)
      (fun x y ↦ rel (toContact P R i x) (toContact P R i y)) := by
  obtain ⟨ha,hb,hc⟩ := surviving P R i hs
  exact block P R i rel hrefl hsym hrel ha hb hc

end Chvatal.V49.Link

end

/- Chvatal.V49.Mix.Region -/
section

/-!
# Separating the two kinds of blocks in the remainder

A first-level module loses exactly its reserve from its core.
At a higher level the remaining block consists of the surviving
vertices of all its cores, represented by the disjoint sum.
-/

namespace Chvatal.V49.Quant.Prepared

open Finset SimpleGraph Incidence
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (R : Set V)

lemma low_high_apart (j : P.First) (i : Link.Idx P) : Disjoint j.val i.val := by
  have hn : j.val ≠ i.val := fun e ↦ Set.disjoint_left.mp
    P.reserves.host.packed.split_levels.2 j.property (e.symm ▸ i.property)
  exact P.reserves.host.packed.disjoint j.property.1 i.property.1 hn

lemma high_location (i : Link.Idx P) : Set.range (Link.includeRest P R i) ⊆ R ∩ i.val := by
  rintro _ ⟨v,rfl⟩
  exact ⟨v.property,(Link.localMap P i v.val).property⟩

lemma high_separate : Pairwise fun i j ↦
    Disjoint (Set.range (Link.includeRest P R i)) (Set.range (Link.includeRest P R j)) := by
  intro i j h
  have hd : Disjoint i.val j.val :=
    P.reserves.host.higher.separate i.property j.property (fun e ↦ h (Subtype.ext e))
  exact hd.mono ((P.high_location R i).trans Set.inter_subset_right)
    ((P.high_location R j).trans Set.inter_subset_right)

lemma low_separate : Pairwise fun i j : P.First ↦
    Disjoint (R ∩ i.val ∪ P.lowQ i) (R ∩ j.val ∪ P.lowQ j) := by
  have hh (i : P.First) : R ∩ i.val ∪ P.lowQ i ⊆ i.val :=
    Set.union_subset Set.inter_subset_right ((P.lowQ_sub i).trans Set.inter_subset_left)
  intro i j h
  exact (P.reserves.first.separate i.property j.property (fun e ↦ h (Subtype.ext e))).mono
    (hh i) (hh j)

lemma levels_separate :
    Disjoint (⋃ j : P.First, R ∩ j.val) (⋃ i, Set.range (Link.includeRest P R i)) := by
  refine Set.disjoint_left.mpr ?_
  intro v hv h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  exact Set.disjoint_left.mp (P.low_high_apart j i) hj.2 (P.high_location R i hi).2

lemma core_regions (hdis : Disjoint P.firstRoots R) :
    (⋃ j : P.First, R ∩ j.val) ∪ (⋃ i, Set.range (Link.includeRest P R i)) =
      R ∩ (↑P.coreVertices : Set V) := by
  ext v
  constructor
  · rintro (hl|hh)
    · obtain ⟨j,hr,hj⟩ := Set.mem_iUnion.mp hl
      let z : ↥j.val := ⟨v,hj⟩
      have hz : z ∉ lowReserve P.reserves j := fun h ↦
        Set.disjoint_left.mp hdis (Set.mem_iUnion.mpr ⟨j,z,h,rfl⟩) hr
      exact ⟨hr,mem_union_left _ (mem_gather.mpr ⟨j,z,mem_sdiff.mpr ⟨mem_univ _,hz⟩,rfl⟩)⟩
    · obtain ⟨i,u,rfl⟩ := Set.mem_iUnion.mp hh
      refine ⟨u.property,mem_union_right _ (mem_gather.mpr ⟨i,Link.localMap P i u.val,?_,rfl⟩)⟩
      exact Set.mem_toFinset.mpr ⟨u.val.1.val,u.val.1.property,u.val.2.property⟩
  · rintro ⟨hr,hv⟩
    rcases mem_union.mp hv with hl|hh
    · obtain ⟨j,z,_,rfl⟩ := mem_gather.mp hl
      exact .inl (Set.mem_iUnion.mpr ⟨j,hr,z.property⟩)
    · obtain ⟨i,z,hz,rfl⟩ := mem_gather.mp hh
      obtain ⟨X,hX,hz⟩ := Set.mem_toFinset.mp hz
      let u : Link.Pool P i := ⟨⟨X,hX⟩,⟨z,hz⟩⟩
      exact .inr (Set.mem_iUnion.mpr ⟨i,⟨u,hr⟩,rfl⟩)

lemma core_end_low {E : Set V} (he : E ⊆ R) (j : P.First) :
    E ∩ (R ∩ j.val) = E ∩ j.val := by
  ext v
  exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,he h.1,h.2⟩⟩

lemma core_end_high {E : Set V} (he : E ⊆ R ∩ (↑P.coreVertices : Set V))
    (hdis : Disjoint P.firstRoots R) (i : Link.Idx P) :
    E ∩ Set.range (Link.includeRest P R i) = E ∩ i.val := by
  refine Set.Subset.antisymm (fun _ hv ↦ ⟨hv.1,(P.high_location R i hv.2).2⟩) ?_
  rintro v ⟨hv,hi⟩
  have h := he hv
  rw [← P.core_regions R hdis] at h
  rcases h with hl | hh
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hl
    exact (Set.disjoint_left.mp (P.low_high_apart j i) hj.2 hi).elim
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
    have hij : i = j := by
      apply Subtype.ext
      by_contra hn
      exact Set.disjoint_left.mp (P.reserves.host.higher.separate i.property j.property hn)
        hi (P.high_location R j hj).2
    exact ⟨hv,hij.symm ▸ hj⟩

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Mix.Middle -/
section

/-!
# The forest before matching the higher contacts

Apply the mixed cover on the actual remainder. In a first-level
module the old roots themselves become ends. In a higher module
the ends are contacts, even in number and pairwise nonconflicting.
The prescribed edge survives because each initial path survives.
-/

namespace Chvatal.V49.Quant.Prepared.TreesAndPaths

open SimpleGraph Modules Strands
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y}

theorem mix (T : P.TreesAndPaths) (R : Set V)
    (hr : P.rest T.forest ⊆ R) (hs : P.coverClasses ⊆ R) (hdis : Disjoint P.firstRoots R)
    (rel : ∀ i, Link.shade P i .Cf → Link.shade P i .Cf → Prop)
    (hrefl : ∀ i v, rel i v v) (hsym : ∀ i ⦃v w⦄, rel i v w → rel i w v)
    (hfew : ∀ i v, {w | rel i v w}.ncard ≤ ⌊(Link.m P i:ℝ)^(0.012:ℝ)⌋₊) :
    ∃ (K : SimpleGraph V) (S : ∀ i, Set ↥(Link.shade P i .Cf)),
      K.Adj x y ∧ Original G (R ∪ P.firstRoots) K ∧
      tips K (R ∪ P.firstRoots) =
        (⋃ i, Link.embed P i '' (Subtype.val '' S i)) ∪ P.firstRoots ∧
      Disjoint (⋃ i, Link.embed P i '' (Subtype.val '' S i)) P.firstRoots ∧
      ∀ i, Even (S i).ncard ∧ (S i).Pairwise fun v w ↦ ¬ rel i v w := by
  obtain ⟨Q,hQ,he,hev,p,hp,hxy⟩ := T.paths_for hr hs
  have he' : Access.pairedEnds Q ⊆ R ∩ (↑P.coreVertices : Set V) :=
    fun _ h ↦ ⟨hs (.inl (he h).1),(he h).2⟩
  let Y (j : P.First) := R ∩ j.val
  let E := (⋃ j, Y j) ∪ ⋃ i, Set.range (Link.includeRest P R i)
  have he'' : Access.pairedEnds Q ⊆ E := by
    rw [show E = R ∩ (↑P.coreVertices : Set V) from P.core_regions R hdis]
    exact he'
  have hc : Cover G (R \ E) (Access.pairedEnds Q) Q := by
    have hh : E = R ∩ (↑P.coreVertices : Set V) := P.core_regions R hdis
    rwa [hh,show R \ (R ∩ (↑P.coreVertices : Set V)) = R \ ↑P.coreVertices by ext; simp]
  have hhigh (i : Link.Idx P) :
      Even (Access.pairedEnds Q ∩ Set.range (Link.includeRest P R i)).ncard := by
    rw [P.core_end_high R he' hdis i]
    exact hev ⟨i.val,i.property.1⟩
  have hlow (j : P.First) : Even (Access.pairedEnds Q ∩ Y j).ncard := by
    unfold Y
    rw [P.core_end_low R (he'.trans Set.inter_subset_left) j]
    exact hev ⟨j.val,j.property.1⟩
  obtain ⟨K,U,hkeep,hK,ht,hsep,hU⟩ := V49.First.mixed
    (e := Link.includeRest P R) (A := fun i ↦ Link.tint P R i .Af)
    (B := fun i ↦ Link.tint P R i .Bf) (C := fun i ↦ Link.tint P R i .Cf)
    (rel := fun i v w ↦ rel i (Link.toContact P R i v) (Link.toContact P R i w))
    Y P.lowQ (P.high_separate R) (fun i ↦ (P.high_location R i).trans Set.inter_subset_left)
    (fun _ ↦ Set.inter_subset_left) hdis.symm (P.low_separate R) (P.levels_separate R)
    hc he'' (fun i ↦ (Link.protected_apart P R i).mono_left (he.trans Set.inter_subset_left))
    hhigh (fun i ↦ Link.block_of_cover P R i hs (rel i) (hrefl i) (hsym i) (hfew i))
    hlow P.lowQ_even P.lowQ_tough (fun j ↦ P.lowQ_expands j Set.inter_subset_right)
  let S (i) := Link.toContact P R i '' U i
  have hend : (⋃ i, Link.includeRest P R i '' (Subtype.val '' U i)) =
      ⋃ i, Link.embed P i '' (Subtype.val '' S i) := by
    apply Set.iUnion_congr
    intro i
    unfold S
    rw [Set.image_image,Set.image_image,Set.image_image]
    rfl
  rw [hend] at ht hsep
  refine ⟨K,S,hkeep p hp hxy,hK,ht,hsep,fun i ↦ ?_⟩
  unfold S
  rw [Set.ncard_image_of_injective _ (Link.toContact P R i).injective]
  refine ⟨(hU i).1,?_⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ hne
  exact (hU i).2 hv hw (fun h ↦ hne (congrArg _ h))

end Chvatal.V49.Quant.Prepared.TreesAndPaths

end

/- Chvatal.V49.Assembly.Higher -/
section

/-!
# Where the higher-level roots and trees lie

The reserve left unused by the marks must be free for the path
cover. The additional roots in a module may use marks and connectors
only. We also relate the integral leaf threshold for the supply to
the scale used for private trees.
-/

namespace Chvatal.V49.Link

open Quant Quant.Incidence SimpleGraph Modules Finset Join.Sample
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P)

lemma grade_lt : level P i - 1 < lastLevel (Nat.card V) := by
  have hh : level P i ≤ lastLevel (Nat.card V) :=
    (P.reserves.host.packed.sparse P.reserves.host.stages
      ⟨i.val,i.property.1⟩).choose_spec.2.1
  have := higher P i
  omega

lemma supply_leaves : (Supply.n (level P i - 1) : ℝ) ≤ (s P i : ℝ)^(0.0001:ℝ) := by
  let a := Supply.n (level P i - 1)
  have he : (a ^ 10000)^400 = m P i := by
    unfold a Supply.n m Quant.width
    rw [← pow_mul,← pow_mul,show level P i-1-1 = level P i-2 by omega]
    congr 1
    ring
  have hc : ((400:ℕ):ℝ) ≠ 0 := by norm_num
  have ha : a^10000 ≤ s P i := by
    unfold s Roots.scaleOf
    apply Nat.le_floor
    rw [← he,Nat.cast_pow (a^10000),← Real.rpow_natCast_mul (Nat.cast_nonneg (a^10000)),
      mul_div_cancel₀ _ hc,
      Real.rpow_one]
  have hh : (a:ℝ)^10000 ≤ s P i := by exact_mod_cast ha
  have hu := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 0.0001)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg a),show ((10000:ℕ):ℝ)*0.0001 = 1 by norm_num,
    Real.rpow_one] at hu
  exact hu

lemma marks_in : hostMap P i '' marks P i ⊆ P.markedZone := by
  rintro _ ⟨z,hz,rfl⟩
  have hu : z ∈ highReserve P.reserves i := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hz
    exact q.property
  refine ⟨mem_union_right _ (Prepared.mem_gather.mpr ⟨i,z,hu,rfl⟩),?_⟩
  intro h
  obtain ⟨j,w,hw,he⟩ := Prepared.mem_gather.mp h
  change w.val = z.val at he
  have hij : i = j := by
    apply Subtype.ext
    by_contra hn
    exact Set.disjoint_left.mp (P.reserves.host.higher.separate i.property j.property hn)
      z.property (he ▸ w.property)
  subst j
  have hwz : w = z := Subtype.ext he
  exact (mem_sdiff.mp hw).2 (hwz.symm ▸ hz)

def strandArea := embed P i '' (shade P i .A ∪ shade P i .W)

def extraArea := hostMap P i '' localClass P i .W'

lemma strand_sub : strandArea P i ⊆ i.val ∩ P.strandZone := by
  rintro _ ⟨z,h,rfl⟩
  exact ⟨(localMap P i z).property,h⟩

lemma extra_sub : extraArea P i ⊆ i.val ∩ P.privateZone := by
  rintro _ ⟨z,h,rfl⟩
  exact ⟨z.property,.inr (mem_part.mp h)⟩

lemma chosen_sub {Q : Set (Group P i)} (h : Q ⊆ marks P i ∪ localClass P i .Z) :
    hostMap P i '' Q ⊆ i.val ∩ P.privateZone := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z.property,.inl ?_⟩
  rcases h hz with hm|hc
  · exact .inl (marks_in P i ⟨z,hm,rfl⟩)
  · exact .inr (mem_part.mp hc)

variable (A : Activation P i)

def strands := hostMap P i '' used P i A

def old := hostMap P i '' tips P i A

lemma strands_sub : strands P i A ⊆ strandArea P i := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨z,A.plan.inside hz,rfl⟩

lemma old_sub : old P i A ⊆ strands P i A :=
  Set.image_mono (Set.image_mono fun _ h ↦ h.1)

lemma old_even : Even (old P i A).ncard := by
  rw [old,tips,Set.ncard_image_of_injective _ (hostMap P i).injective,
    Set.ncard_image_of_injective _ (localMap P i).injective]
  exact A.plan.valid.even

lemma old_positive : (old P i A).Nonempty := by
  obtain ⟨z⟩ := pool_nonempty P i
  exact ((A.plan.valid.nonempty ⟨_,A.plan.contains (A.plan.adj z).1⟩).image
    (localMap P i)).image (hostMap P i)

lemma old_private : Cells.PrivateTrees G (old P i A) (strandArea P i \ strands P i A)
    ((s P i:ℝ)^(0.0001:ℝ)) := by
  have he : strandArea P i \ strands P i A = embed P i '' (shade P i .W \ A.plan.U) := by
    ext v
    constructor
    · rintro ⟨⟨z,h,rfl⟩,hn⟩
      have hu : z ∉ A.plan.U := fun h ↦ hn ⟨_,⟨z,h,rfl⟩,rfl⟩
      exact ⟨z,⟨h.resolve_left (fun ha ↦ hu (A.plan.contains ha)),hu⟩,rfl⟩
    · rintro ⟨z,⟨hz,hn⟩,rfl⟩
      refine ⟨⟨z,.inr hz,rfl⟩,?_⟩
      rintro ⟨_,⟨w,hw,rfl⟩,hh⟩
      exact hn ((embed P i).injective hh ▸ hw)
  have h : Cells.PrivateTrees (host P i) (Strands.tips A.plan.strands A.plan.U)
      (shade P i .W \ A.plan.U) ((s P i:ℝ)^(0.0001:ℝ)) := by
    refine ⟨A.plan.trees.tree,A.plan.trees.root,A.plan.trees.separate,A.plan.trees.inside,?_⟩
    intro r
    have hs : (1:ℝ) ≤ s P i := by exact_mod_cast Roots.one_le (s_large P i)
    exact (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)).trans (A.leaves r)
  rw [he,old,tips,Set.image_image]
  exact h.lift (embed_sub P i)

end

end Chvatal.V49.Link

end

/- Chvatal.V49.Assembly.Batch -/
section

/-!
# Both families of roots in one higher module

The ends of the original strands and the additional roots come
with trees in disjoint regions. Their common leaf bound suffices
for the level of the module.
-/

namespace Chvatal.V49.Link

open Quant SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y) (i : Idx P) (A : Activation P i) {Q : Set (Group P i)}

theorem higher_batch (hq : Q ⊆ outer P i) (even : Even Q.ncard)
    (ht : Cells.PrivateTrees (G.induce i.val) Q (localClass P i .W')
      ((s P i:ℝ)^(0.0001:ℝ))) :
    Nonempty (P.RootBatch i.val (hostMap P i '' (used P i A ∪ Q))
      (hostMap P i '' (tips P i A ∪ Q))) := by
  let C := hostMap P i '' Q
  have he : Even C.ncard := by
    rw [Set.ncard_image_of_injective _ (hostMap P i).injective]
    exact even
  have hs : C ∪ extraArea P i ⊆ i.val ∩ P.privateZone :=
    Set.union_subset (chosen_sub P i hq) (extra_sub P i)
  have ha : Disjoint (strandArea P i) (C ∪ extraArea P i) :=
    P.strand_private.mono (fun _ h ↦ (strand_sub P i h).2) (fun _ h ↦ (hs h).2)
  have hin : strandArea P i ∪ C ∪ extraArea P i ⊆ i.val ∩ P.rootZone := by
    rw [Set.union_assoc]
    exact Set.union_subset (fun _ h ↦ (strand_sub P i h).imp_right Or.inl)
      (fun _ h ↦ (hs h).imp_right Or.inr)
  have hi : strands P i A ∪ C ⊆ i.val ∩ P.rootZone :=
    (Set.union_subset_union (strands_sub P i A) Set.Subset.rfl).trans
      (Set.subset_union_left.trans hin)
  obtain ⟨W,hw,hin',hl,hm,hr⟩ := Strands.root_group (strands_sub P i A)
    (old_sub P i A) ha (old_private P i A) (ht.lift (hostMap_sub P i))
  have hp : Nonempty (Strands.RootGroup (old P i A) C) := by
    obtain ⟨v,hv⟩ := old_positive P i A
    exact ⟨.inl ⟨v,hv⟩⟩
  have hh := higher P i
  rw [Set.image_union,Set.image_union]
  refine ⟨⟨Strands.RootGroup (old P i A) C,inferInstance,hp,?_,level P i - 1,
    grade_lt P i,W,hw,hi,fun a ↦ (hin' a).trans hin,hm,hr,?_,?_,?_⟩⟩
  · rw [Strands.RootGroup,Nat.card_sum,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact (old_even P i A).add he
  · intro v hv
    rw [Prepared.rank,level_eq P i v hv]
  · intro h
    omega
  · exact fun _ a ↦ Nat.cast_le.mp ((supply_leaves P i).trans (hl a))

end

end Chvatal.V49.Link

end

/- Chvatal.V49.Assembly.Roots -/
section

/-!
# The global root set

Use a sum index for the two kinds of modules. Either kind may be absent.
The family of all modules is nonempty, and every module contributes
a positive even number of roots. We retain the disjoint decomposition
of the remaining vertices needed for joining the path systems.
-/

namespace Chvatal.V49.Quant.Prepared

open SimpleGraph Link
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (P : Prepared G x y)

abbrev Block := Idx P ⊕ P.First

def members : P.Block → Set V := Sum.elim Subtype.val Subtype.val

lemma has_block : Nonempty P.Block := by
  obtain ⟨D,hD⟩ := P.reserves.host.nonempty
  rw [P.reserves.host.packed.split_levels.1] at hD
  rcases hD with h|h
  · exact ⟨.inr ⟨D,h⟩⟩
  · exact ⟨.inl ⟨D,h⟩⟩

lemma high_low (i : Idx P) (j : P.First) : Disjoint i.val j.val := by
  refine Set.disjoint_left.mpr fun v hv hw ↦ ?_
  have h := i.property.2 v hv
  rw [j.property.2 v hw] at h
  omega

lemma blocks_apart : Pairwise fun i j ↦ Disjoint (P.members i) (P.members j) := by
  rintro (i|i) (j|j) hn
  · exact P.reserves.host.higher.separate i.property j.property
      (fun he ↦ hn (congrArg Sum.inl (Subtype.ext he)))
  · exact P.high_low i j
  · exact (P.high_low j i).symm
  · exact P.reserves.first.separate i.property j.property
      (fun he ↦ hn (congrArg Sum.inr (Subtype.ext he)))

lemma first_apart (i : Idx P) : Disjoint i.val P.firstRoots := by
  refine Set.disjoint_left.mpr ?_
  intro v hv h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  exact Set.disjoint_left.mp (P.high_low i j) hv (P.lowQ_sub j hj).1

lemma both_levels (H : Idx P → Set V) :
    (⋃ i, Sum.elim H P.lowQ i) = (⋃ i, H i) ∪ P.firstRoots := by
  ext v
  constructor
  · intro hv
    obtain ⟨i|j,h⟩ := Set.mem_iUnion.mp hv
    · exact .inl (Set.mem_iUnion.mpr ⟨i,h⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨j,h⟩)
  · rintro (hv|hv)
    · obtain ⟨i,h⟩ := Set.mem_iUnion.mp hv
      exact Set.mem_iUnion.mpr ⟨.inl i,h⟩
    · obtain ⟨i,h⟩ := Set.mem_iUnion.mp hv
      exact Set.mem_iUnion.mpr ⟨.inr i,h⟩

variable (A : ∀ i, Activation P i) (Q : ∀ i, Set (Group P i))

def highOccupied : Set V := ⋃ i, hostMap P i '' (used P i (A i) ∪ Q i)

def highRoots : Set V := ⋃ i, hostMap P i '' (tips P i (A i) ∪ Q i)

lemma high_apart : Disjoint (P.highOccupied A Q) P.firstRoots := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hh
  obtain ⟨i,z,_,rfl⟩ := Set.mem_iUnion.mp hv
  exact Set.disjoint_left.mp (P.first_apart i) z.property hh

namespace TreesAndPaths

variable {P A Q} (T : P.TreesAndPaths)

theorem prepared (A : ∀ i, Activation P i) (Q : ∀ i, Set (Group P i))
    (hq : ∀ i, Q i ⊆ outer P i) (even : ∀ i, Even (Q i).ncard)
    (ht : ∀ i, Cells.PrivateTrees (G.induce i.val) (Q i) (localClass P i .W')
      ((s P i:ℝ)^(0.0001:ℝ))) :
    ∃ (I : Type u) (r : I → V) (M : Access.Prepared G r T.area) (R : Set V),
      Disjoint (P.highOccupied A Q ∪ P.firstRoots) R ∧
      Set.range r = P.highRoots A Q ∪ P.firstRoots ∧
      M.remaining = ((P.highOccupied A Q ∪ P.firstRoots) ∪ R) \
        (P.highRoots A Q ∪ P.firstRoots) ∧
      P.rest T.forest ⊆ R ∧ P.coverClasses ⊆ R := by
  let : Nonempty P.Block := P.has_block
  let U (i : Idx P) := hostMap P i '' (used P i (A i) ∪ Q i)
  let O (i : Idx P) := hostMap P i '' (tips P i (A i) ∪ Q i)
  have he (j : P.Block) :
      Nonempty (P.RootBatch (P.members j) (Sum.elim U P.lowQ j) (Sum.elim O P.lowQ j)) := by
    rcases j with i|i
    · exact higher_batch P i (A i) (hq i) (even i) (ht i)
    · exact P.first_batch i
  have hh := T.combine P.blocks_apart (fun j ↦ Classical.choice (he j))
  rw [P.both_levels U,P.both_levels O] at hh
  exact hh

end TreesAndPaths

end

end Chvatal.V49.Quant.Prepared

end

/- Chvatal.V49.Collector.Cycle -/
section

/-!
# A cycle through the specified edge

First choose all strand plans, roots and conflict relations. Then
choose the accesses. This fixes the remainder on which to obtain
the cover. Its tips determine an even set of unrelated contacts
in every higher module. Only now do we choose the corresponding
activations. The cover and the resulting links fit together along
exactly those contacts.
-/

namespace Chvatal.V49.Quant.Prepared.TreesAndPaths

open SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {P : Prepared G x y}

theorem cycle (T : P.TreesAndPaths) : V49.Through G x y := by
  let C := fun i ↦ Classical.choice (Link.choices P i)
  let A := fun i ↦ (C i).plan
  let Q := fun i ↦ (C i).roots
  obtain ⟨I,r,M,R,hd,roots,remaining,hr,hs⟩ :=
    T.prepared A Q (fun i ↦ (C i).inside) (fun i ↦ (C i).even) (fun i ↦ (C i).priv)
  obtain ⟨h₁,h₂⟩ := Set.disjoint_union_left.mp hd
  obtain ⟨K,S,he,hk,ends,apart,ok⟩ := T.mix R hr hs h₂
    (fun i ↦ (C i).rel) (fun i ↦ (C i).refl) (fun i ↦ (C i).symm) (fun i ↦ (C i).few)
  obtain ⟨H,links⟩ := Link.together P C S ok
  have sep : Disjoint (P.highOccupied A Q) (R ∪ P.firstRoots) :=
    Set.disjoint_union_right.mpr ⟨h₁,P.high_apart A Q⟩
  rw [Set.union_assoc, Set.union_comm P.firstRoots R] at remaining
  exact links.through_mixed M hk ends apart sep roots remaining he

end Chvatal.V49.Quant.Prepared.TreesAndPaths

namespace Chvatal.V49

universe u

/-- Theorem 1.2 in the 13 December v49 manuscript. -/
theorem theorem_1_2 : Theorem_1_2.{u} := by
  apply Quant.paths_iff.mpr
  intro V _ _ G _ _ _ _ x y _ P T
  exact T.cycle

end Chvatal.V49

end

/- Chvatal.V49.Collector.Main -/
section

/-!
# The numerical bound with both conclusions written out

The two endpoints in the first statement are arbitrary distinct
vertices. To obtain the cycle statement, choose an edge on any
spanning path and apply the result again with its ends prescribed.
-/

namespace Chvatal.V49

open SimpleGraph

universe u

theorem hamilton_connected_10_52 {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 3 ≤ Nat.card V)
    (ht : ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      10^52 * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) :
    ∀ x y, x ≠ y → ∃ p : G.Walk x y,
      p.support.Nodup ∧ (∀ z, z ∈ p.support) ∧ p.length + 1 = Nat.card V := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn
  exact Test.verify G (theorem_1_2 G hn ht)

theorem real_10_52 {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V)
    (ht : ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      (10:ℝ)^52 * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ (S.ncard : ℝ)) :
    HamiltonConnected G := by
  apply theorem_1_2 G hn
  intro S hs
  exact_mod_cast ht S hs

theorem cycle_10_52 {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 3 ≤ Nat.card V)
    (ht : ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      10^52 * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = Nat.card V ∧ ∀ x, x ∈ p.support := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn ⊢
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc : HamiltonConnected G := theorem_1_2 G hn ht
  obtain ⟨x,y,hxy⟩ := exists_pair_ne V
  obtain ⟨p,_⟩ := hc x y hxy
  have hedge : ∃ a b, G.Adj a b := by
    cases p with
    | nil => exact (hxy rfl).elim
    | cons h _ => exact ⟨_,_,h⟩
  obtain ⟨a,b,he⟩ := hedge
  obtain ⟨v,q,hq,_⟩ := hc.through hn he
  exact ⟨v,q,hq.isCycle,hq.length_eq,hq.mem_support⟩

end Chvatal.V49

end
