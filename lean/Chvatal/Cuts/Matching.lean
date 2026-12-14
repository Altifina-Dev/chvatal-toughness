import Chvatal.Cuts.Weak
import Chvatal.Join.Matches

/-! # Presenting the tests as finite sets of edges -/

namespace Chvatal.Cuts

open SimpleGraph Finset Join.Sample
open scoped Classical

variable {V W : Type*} [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W} {j : ℕ}

namespace Test

def edge (M : Test H j) (f : W → V) (i : Fin j) :=
  (f (M.ends i false), f (M.ends i true))

def matching (M : Test H j) (f : W → V) := univ.image (M.edge f)

omit [DecidableEq V] in
lemma edge_inj (M : Test H j) {f : W → V} (hf : Function.Injective f) :
    Function.Injective (M.edge f) := by
  intro i k he
  have hh : (i,false) = (k,false) := M.inj (hf (congrArg Prod.fst he))
  exact (Prod.mk.inj hh).1

lemma matching_card (M : Test H j) {f : W → V} (hf : Function.Injective f) :
    (M.matching f).card = j := by
  rw [matching,card_image_of_injective _ (M.edge_inj hf),card_univ,Fintype.card_fin]

lemma in_ends (M : Test H j) (f : W → V) {x : V} {i : Fin j}
    (hx : x ∈ Join.Sample.ends (M.edge f i)) : ∃ b, x = f (M.ends i b) := by
  rcases mem_insert.mp hx with hx | hx
  · exact ⟨false,hx⟩
  · exact ⟨true,mem_singleton.mp hx⟩

lemma matching_good (M : Test H j) {f : W → V} (hf : Function.Injective f) :
    Matching (M.matching f) := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact fun h ↦ (M.adj i).ne (hf h)
  · intro e he d hd hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨b,hb⟩ := M.in_ends _ hx
    obtain ⟨c,hc⟩ := M.in_ends _ hx'
    have hh : (i,b) = (k,c) := M.inj (hf (hb.symm.trans hc))
    exact hn (congrArg _ (Prod.mk.inj hh).1)

lemma matching_support (M : Test H j) (f : W → V) :
    (↑(Join.Sample.support (M.matching f)) : Set V) ⊆ Set.range f := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨_,rfl⟩
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨_,rfl⟩

lemma matching_retained (M : Test H j) {f : W → V} (hf : Function.Injective f)
    (A : Finset V) :
    (retain (M.matching f) A).card = (M.retained (f ⁻¹' (A : Set V))).card := by
  rw [retain,matching,filter_image,card_image_of_injective _ (M.edge_inj hf)]
  congr 1
  ext i
  simp [retained,edge]
  exact mem_filter.trans (and_iff_right (mem_univ i))

end Test

/-- Selection keeps every tree edge and every edge with two selected
ends. The selected graph may contain further edges. -/
def Preserves (G H : SimpleGraph V) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → H.Adj x y

structure LeafTest (G : SimpleGraph V) (D : Set V) (j : ℕ)
    (M : Finset (V × V)) : Prop where
  matching : Matching M
  adj : ∀ e ∈ M, G.Adj e.1 e.2
  size : M.card = j
  inside : (↑(Join.Sample.support M) : Set V) ⊆ D

lemma leaf_test {U : Set V} (M : Test (G.induce U) j) :
    LeafTest G U j (M.matching Subtype.val) := by
  refine ⟨M.matching_good Subtype.val_injective,?_,M.matching_card Subtype.val_injective,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact M.adj i
  · rintro x hx
    obtain ⟨a,rfl⟩ := M.matching_support Subtype.val hx
    exact a.property

variable [Finite V] {T : SimpleGraph V} {U Y Z : Set V} {r a k : ℕ}

theorem internal_tests (ht : T.Connected) (hp : U ≠ Set.univ)
    (ha : cost T U = a) (ha' : 0 < a) (hn : ¬ Weak G id r j U)
    (hj : 0 < j) {θ : ℝ} (hθ : 0 < θ) (hr : θ ≤ 1)
    (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k) :
    ∃ B : Finset (Finset (V × V)), B.card ≤ k * a ∧ (∀ M ∈ B, LeafTest G U j M) ∧
      ∀ (A : Finset V) (H : SimpleGraph V), T ≤ H → Preserves G H A →
        (∀ M ∈ B, θ * M.card ≤ ((retain M A).card : ℝ)) →
        ∀ Z Y, Slice H r Z Y → U ⊆ Y → False := by
  let _ := Fintype.ofFinite (Atom T U)
  have hc : Fintype.card (Atom T U) ≤ a := by
    rw [← Nat.card_eq_fintype_card, ← ha]
    exact atoms_le ht hp
  obtain ⟨L,hl,he⟩ := strong_tests (strong_of_not_weak T hn) hj hθ hr hc ha' hk
  let f (M : Test (G.induce U) j) := M.matching Subtype.val
  refine ⟨L.image f,card_image_le.trans hl,?_,?_⟩
  · intro N hN
    obtain ⟨M,_,rfl⟩ := mem_image.mp hN
    exact leaf_test M
  intro A H hle hpr htest Z Y hs hu
  obtain ⟨p,hp',hpc⟩ := partition_of_slice hs hle hu
  have hh (M : Test (G.induce U) j) (hm : M ∈ L) :
      θ * j ≤ ((M.retained (Subtype.val ⁻¹' (A : Set V))).card : ℝ) := by
    have := htest _ (mem_image_of_mem f hm)
    unfold f at this
    rwa [M.matching_card Subtype.val_injective, M.matching_retained Subtype.val_injective] at this
  obtain ⟨x,hx,y,hy,e,hne⟩ := he _ hh p hp'
  exact hne (hpc x y (hpr _ hx _ hy e))

end Chvatal.Cuts
