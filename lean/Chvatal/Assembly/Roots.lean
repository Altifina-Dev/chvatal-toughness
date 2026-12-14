import Chvatal.Assembly.Cores
import Chvatal.Cells.Roots
import Chvatal.Strands.Complete.Roots
import Chvatal.Strands.Complete

/-!
# The prepared pieces of the modules

The roots and their trees are chosen before the final contacts.
The same choices also suffice for the later paths to any compatible
even set of contacts. We use both facts in the host graph.
-/

namespace Chvatal.Assembly

open Finset SimpleGraph Modules
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)

open Strands Cells

variable {D} {i : Idx D}

namespace Choices

variable (L : Choices D i)

def strands := embed D i '' L.plan.U

def old := embed D i '' tips L.plan.strands L.plan.U

def fixed := hostMap D i '' L.Q

def used := L.strands ∪ L.fixed

def roots := L.old ∪ L.fixed

end Choices

variable (D) (i : Idx D)

def area := embed D i '' (shade D i 0 ∪ shade D i 1)

def privateSet := hostMap D i '' targets D i

def selected (T : Set (Contact D i)) := embed D i '' (Subtype.val '' T)

lemma area_sub : area D i ⊆ strandArea D := by
  rintro _ ⟨x,hx,rfl⟩
  exact hx

lemma private_sub : privateSet D i ⊆ band D 5 := by
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_filter.mp hx).2

lemma embed_mem (x : Pool D i) : embed D i x ∈ i.val :=
  (localMap D i x).property

lemma selected_inside (T : Set (Contact D i)) : selected D i T ⊆ i.val := by
  rintro _ ⟨x,_,rfl⟩
  exact embed_mem D i x

lemma leaf_bound (hs : Ready.{u} d k C t f q (D.size i) γ c) :
    leafBound D i ≤ (leafCount t (moduleScale (D.size i)) : ℝ) := by
  have hm : 1 ≤ (D.size i : ℝ) := by exact_mod_cast hs.positive
  have h : 1 ≤ moduleScale (D.size i) :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hm (by norm_num))
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by norm_num)).trans hs.leaves

namespace Choices

variable {D} {i : Idx D} (L : Choices D i)

lemma strands_sub : L.strands ⊆ area D i := Set.image_mono L.plan.inside

lemma old_sub : L.old ⊆ L.strands := Set.image_mono fun _ h ↦ h.1

lemma fixed_sub : L.fixed ⊆ exterior D := by
  rintro _ ⟨x,hx,rfl⟩
  exact outer_mem D i (L.inside hx)

lemma private_sub : L.fixed ∪ privateSet D i ⊆ privateArea D :=
  Set.union_subset_union L.fixed_sub (Assembly.private_sub D i)

lemma apart : Disjoint (area D i) (L.fixed ∪ privateSet D i) :=
  (zones_apart D).mono (area_sub D i) L.private_sub

lemma zone : area D i ∪ L.fixed ∪ privateSet D i ⊆ zones D := by
  rw [Set.union_assoc]
  exact Set.union_subset_union (area_sub D i) L.private_sub

lemma inside_module : area D i ∪ L.fixed ∪ privateSet D i ⊆ i.val := by
  rintro _ ((⟨x,_,rfl⟩ | ⟨x,_,rfl⟩) | ⟨x,_,rfl⟩)
  · exact embed_mem D i x
  · exact x.property
  · exact x.property

lemma used_sub : L.used ⊆ area D i ∪ L.fixed ∪ privateSet D i :=
  (Set.union_subset_union L.strands_sub Set.Subset.rfl).trans Set.subset_union_left

lemma old_pos : L.old.Nonempty := by
  obtain ⟨x⟩ := pool_nonempty D i
  exact (L.plan.valid.nonempty
    ⟨_,L.plan.contains (L.plan.adj x).1⟩).image (embed D i)

lemma old_even : Even L.old.ncard := by
  rw [old,Set.ncard_image_of_injective _ (embed D i).injective]
  exact L.plan.valid.even

lemma fixed_even : Even L.fixed.ncard := by
  rw [fixed,Set.ncard_image_of_injective _ (hostMap D i).injective]
  exact L.even

lemma old_trees (hs : Ready.{u} d k C t f q (D.size i) γ c) :
    PrivateTrees G L.old (area D i \ L.strands) (leafBound D i) := by
  have he : area D i \ L.strands = embed D i '' (shade D i 1 \ L.plan.U) := by
    ext x
    constructor
    · rintro ⟨⟨y,h,rfl⟩,hn⟩
      have hy : y ∉ L.plan.U := fun ht ↦ hn ⟨y,ht,rfl⟩
      exact ⟨y,⟨h.resolve_left (fun ht ↦ hy (L.plan.contains ht)),hy⟩,rfl⟩
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      exact ⟨⟨y,.inr hy,rfl⟩,fun ⟨z,hz,he⟩ ↦ hn ((embed D i).injective he ▸ hz)⟩
  rw [he]
  exact (L.plan.trees.privateTrees (leaf_bound D i hs)).lift (embed_sub D i)

lemma fixed_trees : PrivateTrees G L.fixed (privateSet D i) (leafBound D i) :=
  L.trees.lift (hostMap_sub D i)

lemma contacts_apart (T : Set (Contact D i)) :
    Disjoint (localMap D i '' L.plan.U ∪ L.Q) ((localMap D i ∘ contact D i) '' T) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ h ⟨x,_,rfl⟩
  have hs : embed D i x.val ∈ safe D := .inr (.inr x.property)
  refine Set.disjoint_left.mp (zones_safe D) (.inl ?_) hs
  rcases h with ⟨z,hz,he⟩ | h
  · have hh : z = x.val := (localMap D i).injective he
    subst z
    exact .inl (L.plan.inside hz)
  · exact .inr (.inl (outer_mem D i (L.inside h)))

lemma connections (T : Set (Contact D i))
    (h : Even T.ncard ∧ T.Pairwise fun x y ↦ ¬ L.rel x y) :
    ∃ H, Strands.Links G L.used L.roots (selected D i T) H := by
  obtain ⟨H,hh⟩ := L.plan.links (localMap D i) (contact D i) (localMap_sub D i)
    (factor_le D i) (L.matched T h.1 h.2) ((activate_outer D i L.plan).mono_right L.inside)
    (L.contacts_apart T)
  have he := hh.map (hostMap D i) (hostMap_sub D i)
  rw [Set.image_union,Set.image_union,Set.image_image,Set.image_image,Set.image_image] at he
  rw [selected,Set.image_image]
  exact ⟨_,he⟩

end Choices

variable (L : ∀ i : Idx D, Choices D i)

def occupants := ⋃ i, (L i).used

def terminals := ⋃ i, (L i).roots

lemma occupants_sub : occupants D L ⊆ zones D :=
  Set.iUnion_subset fun i ↦ (L i).used_sub.trans (L i).zone

lemma connections (T : ∀ i, Set (Contact D i))
    (h : ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ (L i).rel x y) :
    ∃ H, Strands.Links G (occupants D L) (terminals D L)
      (⋃ i, embed D i '' (Subtype.val '' T i)) H := by
  choose H hh using fun i ↦ (L i).connections (T i) (h i)
  have he (i) : (L i).used ∪ selected D i (T i) ⊆ i.val :=
    Set.union_subset ((L i).used_sub.trans (L i).inside_module) (selected_inside D i _)
  exact ⟨_,Strands.Links.union hh (fun i j hn ↦ (modules_apart D hn).mono (he i) (he j))⟩

end

end Chvatal.Assembly
