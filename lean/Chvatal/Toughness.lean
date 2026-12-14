import Chvatal.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
Theorem 1.1 and the elementary consequences of toughness in Sections 2 and 10.
All deletions use the complement as a vertex type. In particular a deleted vertex
does not count as an isolated component.
-/

open SimpleGraph

namespace Chvatal

universe u

/-- The target of the formalization, with the absolute threshold outside the
quantifier over finite types. This is a proposition, not a proof of it. -/
def Conjecture : Prop :=
  ∃ t : ℕ, 0 < t ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → Tough G t → G.IsHamiltonian

variable {V : Type*} {G H : SimpleGraph V} {s t : ℕ}

/-- Union of open neighborhoods, as in Section 2. -/
def neighbors (G : SimpleGraph V) (I : Set V) : Set V :=
  {y | ∃ x ∈ I, G.Adj x y}

@[simp] theorem neighbors_singleton (G : SimpleGraph V) (v : V) :
    neighbors G {v} = G.neighborSet v := by
  ext y
  simp [neighbors]

theorem Tough.weaken (h : Tough G t) (hst : s ≤ t) : Tough G s :=
  fun S hc ↦ (Nat.mul_le_mul_right _ hst).trans (h S hc)

/-- The last instance of the component estimate in Section 3.4.
For exponent zero the sum counts all components except one. -/
theorem tough_two_of_component_bound
    (h : ∀ S : Set V, 4 * (Nat.card (G.induce Sᶜ).ConnectedComponent - 1) ≤ S.ncard) :
    Tough G 2 := by
  intro S hc
  specialize h S
  omega

variable [Finite V]

theorem Tough.supergraph (h : Tough G t) (hGH : G ≤ H) : Tough H t := by
  intro S hS
  have hi : G.induce Sᶜ ≤ H.induce Sᶜ := fun _ _ he ↦ hGH he
  have hcard := Nat.card_le_card_of_surjective _
    (ConnectedComponent.surjective_map_ofLE hi)
  exact (Nat.mul_le_mul_left t hcard).trans (h S (hS.trans hcard))

/-- Witness that a deletion leaves at least two components. -/
theorem two_components_of_not_reachable {x y : V} (h : ¬ G.Reachable x y) :
    2 ≤ Nat.card G.ConnectedComponent := by
  have hne : G.connectedComponentMk x ≠ G.connectedComponentMk y :=
    fun e ↦ h (ConnectedComponent.exact e)
  simpa only [Set.ncard_pair hne] using
    (Set.ncard_le_card ({G.connectedComponentMk x, G.connectedComponentMk y} :
      Set G.ConnectedComponent))


/-- A deletion of fewer than twice the threshold leaves no disconnected pair. -/
theorem Tough.preconnected_delete (h : Tough G t) {S : Set V} (hs : S.ncard < 2 * t) :
    (G.induce Sᶜ).Preconnected := by
  intro x y
  by_contra hn
  have hc := two_components_of_not_reachable hn
  have := (Nat.mul_le_mul_left t hc).trans (h S hc)
  omega

theorem Tough.connected (h : Tough G t) (ht : 0 < t) [Nonempty V] : G.Connected := by
  refine ⟨?_⟩
  intro x y
  have hxy := h.preconnected_delete (S := ∅) (by simp [ht])
    ⟨x, by simp⟩ ⟨y, by simp⟩
  let f : G.induce (∅ : Set V)ᶜ →g G := ⟨Subtype.val, fun h ↦ h⟩
  exact hxy.map f

/-- Deleting all vertices but two nonadjacent ones is a special case. -/
theorem Tough.order_of_not_top (h : Tough G t) (hne : G ≠ ⊤) :
    2 * t + 2 ≤ Nat.card V := by
  by_contra! hsmall
  apply hne
  apply top_unique
  intro x y hxy
  have hne' := (SimpleGraph.top_adj x y).mp hxy
  let S : Set V := ({x,y} : Set V)ᶜ
  have hx : x ∈ Sᶜ := by simp [S]
  have hy : y ∈ Sᶜ := by simp [S]
  have hc : S.ncard < 2 * t := by
    have := Set.ncard_compl_add_ncard ({x,y} : Set V)
    rw [Set.ncard_pair hne'] at this
    change ({x,y} : Set V)ᶜ.ncard < 2 * t
    omega
  have hr := h.preconnected_delete hc ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨z, hz⟩ := hr.nonempty_neighborSet_left (fun e ↦ hne' (congrArg Subtype.val e))
  have hz' : G.Adj x z.val := hz
  have hzmem := z.property
  simp only [S, compl_compl, Set.mem_insert_iff, Set.mem_singleton_iff] at hzmem
  rcases hzmem with e | e
  · exact (hz'.ne e.symm).elim
  · exact e ▸ hz'

theorem Tough.min_degree (h : Tough G t) (hn : 2 * t + 1 ≤ Nat.card V) (x : V) :
    2 * t ≤ (G.neighborSet x).ncard := by
  by_contra! hx
  let S := G.neighborSet x
  have hc : 1 < Sᶜ.ncard := by
    have := Set.ncard_compl_add_ncard S
    change S.ncard < 2 * t at hx
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (s := Sᶜ)).mp hc
  have hmem : x ∈ Sᶜ := fun he ↦ (show G.Adj x x from he).ne rfl
  have hu : ∀ y : ↥(Sᶜ), x = y.val := by
    intro y
    by_contra hne
    obtain ⟨z, hz⟩ := (h.preconnected_delete (S := S) hx ⟨x,hmem⟩ y).nonempty_neighborSet_left
      (fun e ↦ hne (congrArg Subtype.val e))
    exact z.property hz
  exact hab ((hu ⟨a,ha⟩).symm.trans (hu ⟨b,hb⟩))

/-- The independent set estimate (2), including sets of size at most one. -/
theorem Tough.independent_expansion (h : Tough G t) (hn : 2 * t + 1 ≤ Nat.card V)
    {I : Set V} (hi : G.IsIndepSet I) : t * I.ncard ≤ (neighbors G I).ncard := by
  by_cases hs : 2 ≤ I.ncard
  · let S := neighbors G I
    have hmem : ∀ x : I, x.val ∈ Sᶜ := by
      intro x
      rintro ⟨y, hy, he⟩
      exact (G.isIndepSet_iff.mp hi) hy x.property he.ne he
    let f : I → ↥(Sᶜ) := fun x ↦ ⟨x.val, hmem x⟩
    have hinj : Function.Injective (fun i ↦ (G.induce Sᶜ).connectedComponentMk (f i)) := by
      intro x y heq
      by_contra hne
      have hxy : f x ≠ f y := fun e ↦ hne (Subtype.ext (congrArg (fun z : ↥(Sᶜ) ↦ z.val) e))
      obtain ⟨z, hz⟩ := (ConnectedComponent.exact heq).nonempty_neighborSet_left hxy
      exact z.property ⟨x.val, x.property, hz⟩
    have hn' : I.ncard ≤ Nat.card (G.induce Sᶜ).ConnectedComponent :=
      Nat.card_le_card_of_injective _ hinj
    exact (Nat.mul_le_mul_left _ hn').trans (h S (hs.trans hn'))
  by_cases ho : I.ncard = 1
  · obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp ho
    rw [ho, mul_one, neighbors_singleton]
    have := h.min_degree hn x
    omega
  have : I.ncard = 0 := by omega
  simp [this]

end Chvatal
