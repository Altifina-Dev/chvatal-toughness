import Chvatal.Assembly.Roots
import Chvatal.Strands.Complete.Remainder

/-!
# Attaching switches to the roots fixed by activation and collection

The rank used in the supply bound comes from the module of each
tree. Recording both the exact remaining set and the protected
vertices gives the input for the last cover.
-/

namespace Chvatal.Assembly

open Finset SimpleGraph Modules
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)

open Access

def indexRank (i : Idx D) := (D.module_sparse i).choose - 1

lemma module_rank (i : Idx D) (x : V) (hx : x ∈ i.val) : rank D x = indexRank D i := by
  rw [rank,(D.module_sparse i).choose_spec.2.2.1 x hx,indexRank]

lemma rank_lt (i : Idx D) : indexRank D i < lastLevel D.factorSize (Nat.card V) := by
  have hh := (D.module_sparse i).choose_spec
  unfold indexRank
  omega

lemma scale_rank (i : Idx D) :
    (Scales.second (1/(1000*C)) f (indexRank D i) : ℝ) ^ (1 / 100000000 : ℝ)
      = leafBound D i := by
  rw [indexRank,width_scale,leafBound,show (1/100000000:ℝ) = 0.00000001 by norm_num]
  rfl

lemma ready_at (hs : Setup.{u} d k C t f q γ ξ c) (i : Idx D) :
    Ready.{u} d k C t f q (D.size i) γ c :=
  hs.levels _

lemma switch_supply (hs : Setup.{u} d k C t f q γ ξ c) {I : Type u}
    [Fintype I] [Nonempty I] {U : Set V} (W : I → Rooted G) (lev : I → ℕ)
    (even : Even (Nat.card I)) (trees : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (inside : ∀ i, (W i).tree.verts ⊆ zones D)
    (levels : ∀ i, ∀ x ∈ (W i).tree.verts, rank D x = lev i)
    (valid : ∀ i, lev i < lastLevel D.factorSize (Nat.card V))
    (size : ∀ i, (Scales.second (1/(1000*C)) f (lev i) : ℝ) ^ (1 / 100000000 : ℝ) ≤
      (W i).leaves.ncard)
    (part : U ⊆ zones D) (meet : ∀ i, (W i).tree.verts ∩ U ⊆ {(W i).root.val}) :
    ∃ (M : Prepared G (fun i ↦ (W i).root.val) (exitsArea D)) (R : Set V), Disjoint U R ∧
      M.remaining = (U ∪ R) \ Set.range (fun i ↦ (W i).root.val) ∧
      base D \ exitsArea D ⊆ R ∧ safe D ⊆ R := by
  have he : Disjoint (reserves D) (base D) := (zones_base D).mono_left Set.subset_union_right
  have hz : Disjoint (zones D) (reserves D ∪ base D) :=
    Set.disjoint_union_right.mpr ⟨zones_reserves D,(zones_base D).mono_left Set.subset_union_left⟩
  obtain ⟨F⟩ := hs.switches (lev := lev) W D.trees (regions D)
    (band_disjoint D (by decide)) (band_base D 6) D.host_factor.1
    (fun x ↦ (D.host_factor.2 x).le) (fun j x _ ↦ D.treeDegree j x)
    (fun i ↦ hz.mono_left (inside i)) trees (fun i x hx ↦ levels i x hx.1) valid size
  obtain ⟨M,R,hdis,hrem,hb,hfree⟩ := F.remainder he
    (fun i ↦ (hz.mono_right Set.subset_union_right).mono_left (inside i)) even
    (hz.mono_left part) meet
  refine ⟨M,R,hdis,hrem,hb,?_⟩
  intro x hx
  have hv := Set.disjoint_right.mp (zones_safe D) hx
  exact hfree x (fun h ↦ hv (.inl (part h)))
    (fun h ↦ h.elim (fun h ↦ hv (.inr h)) (Set.disjoint_left.mp (safe_base D) hx))
    (fun i h ↦ hv (.inl (inside i h)))

theorem prepared (hs : Setup.{u} d k C t f q γ ξ c) (L : ∀ i : Idx D, Choices D i) :
    ∃ (I : Type u) (r : I → V) (M : Prepared G r (exitsArea D)) (R : Set V),
      Disjoint (occupants D L) R ∧ Set.range r = terminals D L ∧
      M.remaining = (occupants D L ∪ R) \ terminals D L ∧
      base D \ exitsArea D ⊆ R ∧ safe D ⊆ R := by
  let : Nonempty (Idx D) := D.nonempty.to_subtype
  obtain ⟨I,fi,ni,even,W,owner,trees,inside,size,meet,roots⟩ :=
    Strands.combine_roots (modules_apart D) (fun i ↦ (L i).strands_sub)
      (fun i ↦ (L i).old_sub) (fun i ↦ (L i).apart) (fun i ↦ (L i).inside_module)
      (fun i ↦ (L i).old_pos) (fun i ↦ (L i).old_even) (fun i ↦ (L i).fixed_even)
      (fun i ↦ (L i).old_trees (ready_at D hs i)) (fun i ↦ (L i).fixed_trees)
  obtain ⟨M,R,hdis,hrem,hb,hsafe⟩ := switch_supply D hs W (fun b ↦ indexRank D (owner b))
    even trees (fun b ↦ (inside b).trans (L _).zone)
    (fun b x hx ↦ module_rank D _ x ((L _).inside_module (inside b hx)))
    (fun b ↦ rank_lt D _) (fun b ↦ (scale_rank D _).trans_le (size b))
    (occupants_sub D L) meet
  rw [roots] at hrem
  exact ⟨I,_,M,R,hdis,roots,hrem,hb,hsafe⟩

end

end Chvatal.Assembly
