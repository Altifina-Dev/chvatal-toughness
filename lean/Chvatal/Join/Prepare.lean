import Chvatal.Join.Parts

/-!
# Thresholds and construction of the tough subsets

The order of choices is important. The list cutoff depends only
on the probability. The expansion needed for the partitions and
the input toughness may then depend on the factor degree and
both requested integer bounds.
-/

namespace Chvatal.Join.Sample

open Finset ShortTrees SimpleGraph
open scoped Classical

noncomputable section

universe u v w

variable {p : ℝ} {ℓ f Q ρ t : ℕ}

structure Ready (p : ℝ) (ℓ f Q ρ t : ℕ) : Prop where
  data : ∃ (r : Parameters) (R T : ℕ), r.f = f ∧ r.μ = p / 2 ∧ r.lam ≤ 1 ∧
    r.D = f^6 ∧ r.t = t ∧ 8 * Q ≤ r.j ∧ (r.j + 1) * (r.m + r.j) ≤ R ∧
    ρ ≤ R ∧ ℓ ≤ T ∧ 100 * T ≤ t ∧ 50 * (R : ℝ) ≤ p / 2 * (49 * T)

lemma ready (hp : 0 < p) (hQ : 0 < Q) (hf : 0 < f) (ℓ ρ : ℕ) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t → Ready p ℓ f Q ρ t := by
  let j := 100 * Q
  let m := 8 * j * (2 + f^6)
  let R := max ρ ((j + 1) * (m + j))
  obtain ⟨T, ht⟩ := exists_nat_gt (50 * (R : ℝ) / (p / 2 * 49))
  obtain ⟨a, ha⟩ := exists_nat_gt (8 * (100 * (Q : ℝ)) * (2 + (f : ℝ)^6 + 1 / (p / 2)))
  let t₀ := max (a + 1) (100 * max ℓ T)
  refine ⟨t₀, by unfold t₀; omega, ?_⟩
  intro t hh
  have ha' := (le_max_left _ _).trans hh
  have ht' := (le_max_right _ _).trans hh
  let r := sampleParameters hp hQ hf (by omega : 0 < t)
    (ha.le.trans (Nat.cast_le.mpr (by omega)))
  refine ⟨r, R, max ℓ T, rfl, rfl, le_refl _, rfl, rfl, ?_, le_max_right _ _,
    le_max_left _ _, le_max_left _ _, ht', ?_⟩
  · change 8 * Q ≤ 100 * Q
    omega
  · have h := (div_le_iff₀ (by positivity : 0 < p / 2 * 49)).mp
      (ht.le.trans (Nat.cast_le.mpr (le_max_right ℓ T)))
    linarith

variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I] {G F : SimpleGraph V}
    {B : Type w} [Fintype B] {Z : B → Type u} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    {e : ∀ i, Z i ↪ V} {S : I → Finset V} {n : I → ℕ}

/-- The hypotheses on the graph, its parts and the ordinary lists. -/
structure Setup (G F : SimpleGraph V) (e : ∀ i, Z i ↪ V) (S : I → Finset V) (n : I → ℕ)
    (ℓ f t : ℕ) : Prop where
  parts : Parts G e
  tough : ∀ i, Tough (G.comap (e i)) t
  order : ∀ i, 2 * t + 1 ≤ Nat.card (Z i)
  sub : F ≤ G
  degree : ∀ x, (F.neighborSet x).ncard = f
  ordinary : Ordinary ℓ S n
  maxLength : ∀ i, n i ≤ f
  factLists : FactorLists F f S n

/-- All conclusions of (i), recorded for the graphs on their original
vertex types. -/
def Good (G : SimpleGraph V) (e : ∀ i, Z i ↪ V) (Y : Finset V) (Q ρ : ℕ) : Prop :=
  ∀ i, Tough ((G.comap (e i)).induce (↑(part (e i) Y) : Set (Z i))) Q ∧
    Expands (G.comap (e i)) (part (e i) Y) ρ

theorem prepare (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (h : Setup G F e S n ℓ f t) :
    ∃ P Y : Finset V, P ⊆ Y ∧ Balanced p S n P ∧
      (∀ W ∈ lists S, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∀ U : Finset V, Y ⊆ U → Good G e U Q ρ := by
  obtain ⟨r, R, T, hf, hμ, hlam, hD, ht, hj, hR, hρ, hℓ, ht', hsize⟩ := hr.data
  have hex : ∀ I : Set V, G.IsIndepSet I → 100 * T * I.ncard ≤ (neighbors G I).ncard :=
    fun I hi ↦ (Nat.mul_le_mul_right _ ht').trans (h.parts.expansion h.tough h.order I hi)
  obtain ⟨P, hb, hP⟩ := first hp hp' scale h.ordinary hℓ hsize hex
  have hn : ∀ i, (scope (e i)).Nonempty := fun i ↦ Parts.nonempty i (h.order i)
  have he : ∀ i, ToughOn G (scope (e i)) r.t := by
    rw [ht]
    exact fun i ↦ scope_tough _ (h.tough i)
  have hinc : ∀ x, r.μ * r.f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ) := by
    rw [hμ, hf]
    exact hb.incoming h.factLists h.degree
  obtain ⟨Y, hy, hg, hu⟩ := enlarge (fun i ↦ scope (e i)) hj hR hP hn h.parts.separate
    h.parts.closed h.sub (fun x ↦ (h.degree x).trans hf.symm) hinc hlam he (lists := lists S)
    (fun x ↦ (h.ordinary.frequency scale.pos h.maxLength x).trans_eq hD.symm)
  refine ⟨P, Y, hy, hb, hg, ?_⟩
  intro U hU i
  refine ⟨part_tough _ _ (hu _ hU i), h.parts.local_expansion ?_ i⟩
  intro A ha
  refine (Nat.mul_le_mul_right _ hρ).trans ((hP A ha).trans (card_le_card ?_))
  intro x hx
  obtain ⟨y, hy', hx'⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y, hy', filter_subset_filter _ (hy.trans hU) hx'⟩

end

end Chvatal.Join.Sample
