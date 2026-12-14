import Chvatal.Modules.Group
import Chvatal.Modules.Initial

/-!
# Disjoint lists of neighbors in the selected sets

Saturated vertices have many neighbors among vertices promoted
using them. Unsaturated vertices admit a large independent subset.
The resulting Hall condition supplies one disjoint list per
uncovered vertex. Inside a module only the independent-set
estimate is needed.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G K F : SimpleGraph V} {A : Levels V}
    {B P X : Finset V} {k f b m l t r : ℕ} {H : ℕ → ℕ} {D : Set (Set V)}

def Children (G : SimpleGraph V) (B P : Finset V) (m : ℕ) : Prop :=
  ∃ J : V → Finset V, (↑B : Set V).PairwiseDisjoint J ∧
    ∀ x ∈ B, (J x).card = m ∧ J x ⊆ offers G P x

omit [Fintype V] in
lemma children (h : ∀ X ⊆ B, m * X.card ≤ (X.biUnion (offers G P)).card) :
    Children G B P m := by
  let O (p : ↥B × Fin m) := offers G P p.1.val
  have hall : ∀ A : Finset (↥B × Fin m), A.card ≤ (A.biUnion O).card := by
    intro A
    let Z := A.image (fun p ↦ p.1.val)
    have hz : Z ⊆ B := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      exact p.1.property
    have hc : A.card ≤ (Z ×ˢ (univ : Finset (Fin m))).card := by
      apply card_le_card_of_injOn (fun p ↦ (p.1.val, p.2))
      · exact fun _ hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
      · exact fun _ _ _ _ he ↦ Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
    rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm] at hc
    refine hc.trans ((h Z hz).trans (card_le_card ?_))
    apply biUnion_subset.mpr
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨p, hp, hy⟩
  obtain ⟨f, hf, hO⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp hall
  let J (x : V) := if hx : x ∈ B then univ.image (fun i ↦ f (⟨x, hx⟩, i)) else ∅
  refine ⟨J, ?_, ?_⟩
  · intro x hx y hy hne
    have hx' : x ∈ B := hx
    have hy' : y ∈ B := hy
    change Disjoint (J x) (J y)
    simp only [J, dite_eq_left hx', dite_eq_left hy']
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, he⟩ := mem_image.mp hv'
    exact hne (congrArg Subtype.val (Prod.mk.inj (hf he)).1.symm)
  · intro x hx
    simp only [J, dite_eq_left hx]
    constructor
    · rw [card_image_of_injective _ (fun _ _ he ↦ (Prod.mk.inj (hf he)).2),
        card_univ, Fintype.card_fin]
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hO _

lemma saturated_count (h : A.Valid G H b f l l)
    (hy : BalancedFirst (firstBank A F K b f) P) (X : Finset V) :
    f * (X.filter (fun v ↦ (A.users v).card = f)).card ≤
      2000 * (b * (X.biUnion (offers G P)).card) := by
  let S := X.filter (fun v ↦ (A.users v).card = f)
  let N := X.biUnion (offers G P)
  let R (v y : V) := v ∈ A.list y
  have hh (v) (hv : v ∈ S) : f ≤ 2000 * (N.bipartiteAbove R v).card := by
    obtain ⟨hx, he⟩ := mem_filter.mp hv
    have hu : A.users v ∈ firstBank A F K b f := Or.inr ⟨v, he.ge, rfl⟩
    refine he.ge.trans ((hy _ hu).1.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
    intro y hy
    obtain ⟨hy, hP⟩ := mem_inter.mp hy
    have hlist := A.mem_users.mp hy
    have hadj := (h.list_adj _ _ hlist).1.symm
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, hx, mem_filter.mpr ⟨hP, hadj⟩⟩, hlist⟩
  have hlo := sum_le_sum hh
  have he (y) (_ : y ∈ N) : (S.bipartiteBelow R y).card ≤ b :=
    (card_le_card (fun _ hx ↦ (mem_filter.mp hx).2)).trans (h.list_size _)
  have hhi := sum_le_sum he
  rw [sum_const, smul_eq_mul, Nat.mul_comm, ← mul_sum,
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R] at hlo
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at hhi
  exact hlo.trans (Nat.mul_le_mul_left _ hhi)

lemma mixed_hall (h : A.Valid G H b f l l)
    (hy : BalancedFirst (firstBank A F K b f) P)
    (hl : ∀ x, (A.low G f x).card < b) (hex : Expands G P r)
    (hprop : ∀ Y ⊆ X, ∀ i, (∀ x ∈ Y, A.level x = i) →
      HasIndependent G (↑Y : Set V) k)
    (hf : 0 < f) (hcost : 4000 * b * m ≤ f) (hr : 4 * m * b * k ≤ r) :
    m * X.card ≤ (X.biUnion (offers G P)).card := by
  let S := X.filter (fun v ↦ (A.users v).card = f)
  let U := X.filter (fun v ↦ ¬ (A.users v).card = f)
  let N := X.biUnion (offers G P)
  have hX : S.card + U.card = X.card := card_filter_add_card_filter_not _
  have hs : 2 * m * S.card ≤ N.card := by
    have hh : f * S.card ≤ 2000 * (b * N.card) := saturated_count h hy X
    apply Nat.le_of_mul_le_mul_left _ hf
    linarith only [Nat.mul_le_mul_left (2*m) hh, Nat.mul_le_mul_right N.card hcost]
  have hu : 2 * m * U.card ≤ N.card := by
    have hu' : U ⊆ X := filter_subset _ _
    obtain ⟨I, hi, hI, hc⟩ := levels_independent (A := A) (f := f) (X := U)
      (fun _ hx ↦ (mem_filter.mp hx).2) hl (fun Y hY ↦ hprop Y (hY.trans hu'))
    have hh : r * I.card ≤ N.card :=
      (hex _ hI).trans (card_le_card (biUnion_subset.mpr fun x hx _ hy ↦
        mem_biUnion.mpr ⟨x, hu' (hi hx), hy⟩))
    linarith only [Nat.mul_le_mul_left (2*m) hc, Nat.mul_le_mul_right I.card hr, hh]
  change m * X.card ≤ N.card
  rw [← hX, Nat.mul_add]
  linarith only [hs, hu]

lemma module_lists {s : ℕ} (h : A.Valid G H b f l l) (hb : 0 < b)
    (hc : ∀ i, 1 ≤ i → i ≤ l → A.Closed G H b f i)
    (hl : 1 ≤ l) (hn : Nat.card V ≤ H l)
    (hy : BalancedFirst (firstBank A F K b f) P) (hex : Expands G P r)
    (hp : Packed (ModuleSet G A l s t) (↑P : Set V)ᶜ D) (hs : 0 < s)
    (hB : (↑B : Set V) ⊆ (↑P : Set V)ᶜ \ ⋃₀ D)
    (hf : 4*b ≤ f) (hcost : 4000 * b * m ≤ f)
    (hr : 4 * m * b * moduleBound s t f ≤ r) : Children G B P m := by
  apply children
  intro X hx
  refine mixed_hall h hy (Levels.unsaturated h hb hc) hex ?_ (by omega) hcost hr
  intro Y hy i hi
  by_cases hn' : Y.Nonempty
  · obtain ⟨y, hy'⟩ := hn'
    have h₁ := (h.bounds y).1.trans_eq (hi y hy')
    exact hp.module_bound hs (by omega) hf (hc l hl (le_refl _)) hn
      (fun _ hz ↦ hB (hx (hy hz))) h₁ hi
  · rw [not_nonempty_iff_eq_empty.mp hn', coe_empty]
    exact ⟨∅, Set.Subset.refl _, G.isIndepSet_iff.mpr (by simp), by simp⟩

lemma core_lists {s : ℕ} (hex : Expands G P r)
    (hp : Packed (Core G s t) (↑P : Set V)ᶜ D) (hs : 0 < s)
    (hB : (↑B : Set V) ⊆ (↑P : Set V)ᶜ \ ⋃₀ D)
    (hr : m * (s + 2*t) ≤ r) : Children G B P m := by
  apply children
  intro X hx
  have hh : HasIndependent G (↑X : Set V) (s + 2*t) :=
    hp.core_bound hs (fun _ hz ↦ hB (hx hz))
  obtain ⟨I, hi, hI, hc⟩ := hh.finset
  refine (Nat.mul_le_mul_left m hc).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ hr).trans ((hex I hI).trans (card_le_card ?_))
  exact biUnion_subset.mpr fun x hx _ hy ↦ mem_biUnion.mpr ⟨x, hi hx, hy⟩

end

end Chvatal.Modules
