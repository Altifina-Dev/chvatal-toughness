import Chvatal.Toughness
import Chvatal.Factor.Count
import Mathlib.Order.Preorder.Finite

/-!
# Expansion excludes the factor obstruction

For low-degree vertices of Y take a maximal independent set I. Its
neighborhood in G − X covers all the other low-degree vertices. Its
neighborhood in G is much larger, so X must pay for those vertices.
The high-degree vertices are accounted for by their own incidences.
-/

namespace Chvatal

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {k f t : ℕ}

theorem independent_dominating (G : SimpleGraph V) (Y : Set V) :
    ∃ I : Set V, I ⊆ Y ∧ G.IsIndepSet I ∧ Y ⊆ I ∪ neighbors G I := by
  classical
  let T : Set (Set V) := {I | I ⊆ Y ∧ G.IsIndepSet I}
  have ht : T.Nonempty := ⟨∅, Set.empty_subset _, G.isIndepSet_iff.mpr (by simp)⟩
  obtain ⟨I, ⟨hI, hi⟩, hm⟩ := T.toFinite.exists_maximal ht
  refine ⟨I, hI, hi, ?_⟩
  intro x hx
  by_cases hn : x ∈ neighbors G I
  · exact .inr hn
  have he : G.IsIndepSet (insert x I) := by
    apply G.isIndepSet_iff.mpr
    intro a ha b hb hab e
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hn ⟨b, hb, e.symm⟩
    · exact hn ⟨a, ha, e⟩
    · exact G.isIndepSet_iff.mp hi ha hb hab e
  exact .inl (hm (y := insert x I) ⟨Set.insert_subset hx hI,he⟩
    (Set.subset_insert _ _) (Set.mem_insert _ _))

theorem neighbors_bound (h : ∀ x ∈ Y, (G.neighborSet x \ X).ncard ≤ k) :
    (neighbors G Y \ X).ncard ≤ k * Y.ncard := by
  induction Y, Y.toFinite using Set.Finite.induction_on with
  | empty => simp [neighbors]
  | @insert x Y hx _ ih =>
    have hsub : neighbors G (insert x Y) \ X ⊆
        (G.neighborSet x \ X) ∪ (neighbors G Y \ X) := by
      rintro y ⟨⟨a,ha,e⟩,hn⟩
      rcases ha with rfl | ha
      · exact .inl ⟨e,hn⟩
      · exact .inr ⟨⟨a,ha,e⟩,hn⟩
    rw [Set.ncard_insert_of_notMem hx, Nat.mul_succ, Nat.add_comm]
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (h x (Set.mem_insert _ _)) (ih fun y hy ↦ h y (.inr hy))))

namespace Factor

lemma cost_high (h : ∀ x ∈ Y, k ≤ (G.neighborSet x \ X).ncard) :
    k * Y.ncard ≤ (cost G X Y).ncard := by
  induction Y, Y.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert x Y hx _ ih =>
    let g : ↥(G.neighborSet x \ X) → G.Dart := fun y ↦ ⟨(x, y.val), y.property.1⟩
    have hg : Function.Injective g := fun _ _ e ↦
      Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) e)
    have hd : Disjoint (Set.range g) (cost G X Y) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨y,rfl⟩ hy
      exact hx hy.1
    have hs : Set.range g ∪ cost G X Y ⊆ cost G X (insert x Y) := by
      rintro d (⟨y,rfl⟩|⟨hy,hn⟩)
      · exact ⟨.inl rfl, y.property.2⟩
      · exact ⟨.inr hy, hn⟩
    rw [Set.ncard_insert_of_notMem hx, Nat.mul_succ, Nat.add_comm]
    apply le_trans _ (Set.ncard_le_ncard hs)
    rw [Set.ncard_union_eq hd, Set.ncard_range_of_injective hg, Nat.card_coe_set_eq]
    exact Nat.add_le_add (h x (Set.mem_insert _ _)) (ih fun y hy ↦ h y (.inr hy))

lemma cost_low (hd : Disjoint X Y) (hk : k * (k + 1) + k ≤ t)
    (hex : ∀ I : Set V, G.IsIndepSet I → t * I.ncard ≤ (neighbors G I).ncard)
    (h : ∀ x ∈ Y, (G.neighborSet x \ X).ncard ≤ k) :
    k * Y.ncard ≤ X.ncard := by
  obtain ⟨I,hI,hi,hcover⟩ := independent_dominating G Y
  have hn := neighbors_bound (Y := I) (fun x hx ↦ h x (hI hx))
  have hs : Y ⊆ I ∪ (neighbors G I \ X) := by
    intro x hx
    rcases hcover hx with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', fun he ↦ Set.disjoint_left.mp hd he hx⟩
  have hb : Y.ncard ≤ (k + 1) * I.ncard := by
    have := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
    rw [Nat.succ_mul]
    omega
  have he := (Nat.mul_le_mul_right I.ncard hk).trans (hex I hi)
  rw [Nat.add_mul, Nat.mul_assoc] at he
  have hn' := Set.le_ncard_sdiff X (neighbors G I)
  have := Nat.mul_le_mul_left k hb
  omega

theorem cost_bound (hd : Disjoint X Y) (hk : k * (k + 1) + k ≤ t)
    (hex : ∀ I : Set V, G.IsIndepSet I → t * I.ncard ≤ (neighbors G I).ncard) :
    k * Y.ncard ≤ X.ncard + (cost G X Y).ncard := by
  let L : Set V := {x ∈ Y | (G.neighborSet x \ X).ncard ≤ k}
  have hl : L ⊆ Y := fun _ h ↦ h.1
  have h1 := cost_low (hd.mono_right hl) hk hex (fun _ hx ↦ hx.2)
  have h2 : k * (Y \ L).ncard ≤ (cost G X (Y \ L)).ncard := by
    apply cost_high
    intro x hx
    exact le_of_not_ge (fun e ↦ hx.2 ⟨hx.1, e⟩)
  have hs : cost G X (Y \ L) ⊆ cost G X Y := fun _ h ↦ ⟨h.1.1, h.2⟩
  have he : Y.ncard = L.ncard + (Y \ L).ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_right, Set.union_sdiff_cancel hl]
  rw [he, Nat.mul_add]
  exact Nat.add_le_add h1 (h2.trans (Set.ncard_le_ncard hs))

end Factor

end Chvatal
