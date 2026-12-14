import Chvatal.Access.Supply

/-!
# Real fractions in the supply lemma

The input gives the full patches and lists before restricting them to
the two reserves. The lower bound b can be any integer at least γf.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V K : Type*} {G : SimpleGraph V} {rank : V → ℕ} {S T : Set V}
    {d f b l k : ℕ} {H : ℕ → ℕ} {β γ ξ : ℝ}

/-- The load and degree assumptions for patches and lists, prior to
choosing the parent edges. -/
structure Regions (G : SimpleGraph V) (S T : Set V) (rank : V → ℕ) (l : ℕ)
    (K : Type*) (b f : ℕ) (H : ℕ → ℕ) (β : ℝ) where
  vertices : K → Set V
  graph : ∀ j, SimpleGraph (vertices j)
  edges : ∀ j (x y : vertices j), (graph j).Adj x y → G.Adj x.val y.val
  separate : Pairwise fun i j ↦ Disjoint (vertices i) (vertices j)
  level : ∀ j, ∀ x ∈ vertices j, ∀ y ∈ vertices j, rank x = rank y
  order : ∀ j, ∀ x ∈ vertices j, (vertices j).ncard ≤ H (rank x)
  lower : ∀ j (x : vertices j), b ≤ ((graph j).neighborSet x).ncard
  upper : ∀ j (x : vertices j), ((graph j).neighborSet x).ncard ≤ f
  patchFraction : ∀ j (x : vertices j), β * ((graph j).neighborSet x).ncard ≤
    (((graph j).neighborSet x ∩ {y | y.val ∈ S}).ncard : ℝ)
  entries : V → Set V
  valid : ∀ x, rank x < l → (¬∃ j, x ∈ vertices j) →
    b ≤ (entries x).ncard ∧ (∀ y ∈ entries x, G.Adj x y ∧ rank y < rank x) ∧
    β * (entries x).ncard ≤ ((entries x ∩ T).ncard : ℝ)
  count : ∀ y, {x | y ∈ entries x}.ncard ≤ f

lemma restrict_count (hβ : 0 < β) (hd : 1 ≤ d * (β * γ)) (hb : γ * f ≤ (b : ℝ))
    {m n : ℕ} (hm : b ≤ m) (hn : β * m ≤ (n : ℝ)) : f ≤ d * n := by
  have he : (f : ℝ) ≤ d * (n : ℝ) := calc
    _ ≤ (d * (β * γ)) * f := le_mul_of_one_le_left (by positivity) hd
    _ = d * (β * (γ * f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hb.trans (by exact_mod_cast hm)) hβ.le).trans hn) (by positivity)
  exact_mod_cast he

lemma Regions.restrict [Finite V] (R : Regions G S T rank l K b f H β)
    (hβ : 0 < β) (hd : 1 ≤ d * (β * γ)) (hb : γ * f ≤ (b : ℝ)) :
    ∃ P : Patches G S rank K d f H, Nonempty (Lists G rank l S T P.starts d f) := by
  let P : Patches G S rank K d f H :=
    ⟨R.vertices, R.graph, R.edges, R.separate, R.level, R.order,
      fun j x ↦ restrict_count hβ hd hb (R.lower j x) (R.patchFraction j x), R.upper⟩
  have hn (x : listed rank l S P.starts) : ¬∃ j, x.val ∈ R.vertices j :=
    fun h ↦ x.property.2.2 ⟨x.property.2.1, h⟩
  refine ⟨P, ⟨⟨fun x ↦ R.entries x ∩ T, ?_, ?_, ?_⟩⟩⟩
  · intro x y hy
    obtain ⟨e, lt⟩ := (R.valid x x.property.1 (hn x)).2.1 y hy.1
    exact ⟨e, hy.2, lt⟩
  · intro x
    have h := R.valid x x.property.1 (hn x)
    exact restrict_count hβ hd hb h.1 h.2.2
  · intro y
    exact (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h ↦ h.1)
      Subtype.val_injective.injOn).trans (R.count y)

lemma exit_count (hk : 1 ≤ k * (ξ/2)) (hf : 4 ≤ ξ * f)
    {n : ℕ} (hn : ξ * f ≤ (n : ℝ)) : f ≤ (n-2) * k := by
  have he : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have h : (f : ℝ) ≤ ((n-2 : ℕ) : ℝ) * k := calc
    _ ≤ (k * (ξ/2)) * f := le_mul_of_one_le_left (by positivity) hk
    _ = (ξ * f / 2) * k := by ring
    _ ≤ _ := by
      rw [Nat.cast_sub he, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast h

end Chvatal.Access
