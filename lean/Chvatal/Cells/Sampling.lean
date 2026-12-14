import Chvatal.Cells.Assignment
import Chvatal.Thinning.Selection
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sampling the second endpoints of the connector paths

The connector is fixed before sampling. Its owner is the fixed tail.
An incoming arc at a mark determines a neighboring connector, and a
possible internal arc determines a distinct edge in the host induced by
the marks in question and all the connectors they own.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph LocalLemma Thinning Function
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {R Z : Set V} {d : ℕ}

def candidates (G : SimpleGraph V) (c : Index R d ↪ Z) (j : Index R d) : Set R :=
  nbr G R (c j).val \ {j.1}

variable [Fintype V] (c : Index R d ↪ Z)

theorem candidates_lower {a : ℝ} (hl : ∀ z ∈ Z, a + 1 ≤ ((R ∩ G.neighborSet z).ncard : ℝ))
    (j : Index R d) : a ≤ ((candidates G c j).ncard : ℝ) := by
  have ha := hl _ (c j).2
  rw [← nbr_card] at ha
  have hsub : nbr G R (c j).val ⊆ candidates G c j ∪ {j.1} := by
    intro x hx
    by_cases h : x = j.1
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hh := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_singleton] at hh
  have hh' : ((nbr G R (c j).val).ncard : ℝ) ≤ (candidates G c j).ncard + 1 := by
    exact_mod_cast hh
  linarith

def distribution (G : SimpleGraph V) (h : ∀ j, 0 < (candidates G c j).ncard) :
    ProductLaw (fun _ : Index R d => R) where
  mass j x := if x ∈ candidates G c j then 1 / (candidates G c j).ncard else 0
  nonneg _ _ := by split <;> positivity
  total j := by
    let S := candidates G c j
    have hp : (0 : ℝ) < S.ncard := by exact_mod_cast h j
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he : (univ.filter fun v => v ∈ S).card = S.ncard := by
      rw [← Set.ncard_coe_finset]
      simp
    rw [he]
    change (S.ncard : ℝ) * (1 / S.ncard) = 1
    field_simp

variable {c} {a : ℝ} {D : ProductLaw (fun _ : Index R d => R)}

private theorem estimate {K : Type*} [Finite K] (E : Finset (Index R d × R))
    (p : Index R d × R → K) (T : Set K)
    (ha : 0 < a) (hm : ∀ j v, D.mass j v ≤ 1 / a)
    (hs : ∀ e ∈ E, 0 < D.mass e.1 e.2 → p e ∈ T)
    (hi : Set.InjOn p (↑E : Set (Index R d × R))) :
    expected D E ≤ T.ncard * (1 / a) := by
  let S := E.filter fun e => 0 < D.mass e.1 e.2
  have hsub : S ⊆ E := filter_subset _ _
  have he : expected D E = ∑ e ∈ S, D.mass e.1 e.2 := by
    refine (sum_subset hsub ?_).symm
    intro e he he'
    exact le_antisymm (le_of_not_gt (fun h => he' (mem_filter.mpr ⟨he, h⟩))) (D.nonneg _ _)
  have hc : S.card ≤ T.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn p
      (fun e he => hs e (hsub he) (mem_filter.mp he).2) (hi.mono (fun _ h => hsub h))
  rw [he]
  refine (S.sum_le_card_nsmul _ _ (fun e _ => hm e.1 e.2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (one_div_pos.mpr ha).le

private theorem incident_estimate {t : ℝ} (ha : 0 < a)
    (hm : ∀ j v, D.mass j v ≤ 1 / a)
    (hadj : ∀ j v, 0 < D.mass j v → G.Adj (c j).val v.val)
    (ht : ∀ x ∈ R, ((Z ∩ G.neighborSet x).ncard : ℝ) ≤ t) (v : R) :
    expected D ((arcs Prod.fst).incident v) ≤ d + t * (1 / a) := by
  let E : Finset (Index R d × R) := (arcs Prod.fst).incident v
  let outE := E.filter fun e => e.1.1 = v
  let inE := E.filter fun e => ¬ e.1.1 = v
  have hout : expected D outE ≤ d := by
    let C := fun k : Fin d => univ.image fun w : R => ((v, k), w)
    have hcover (e) (he : e ∈ outE) : ∃ k ∈ univ, e ∈ C k := by
      obtain ⟨⟨u, k⟩, w⟩ := e
      have hu : u = v := (mem_filter.mp he).2
      subst u
      exact ⟨k, mem_univ _, mem_image_of_mem _ (mem_univ w)⟩
    have hc (k : Fin d) : ∑ e ∈ C k, D.mass e.1 e.2 = 1 := by
      unfold C
      rw [sum_image (Function.Injective.injOn (fun a b h => (Prod.mk.inj h).2))]
      exact D.total _
    refine (sum_covered C (fun _ => D.nonneg _ _) hcover).trans ?_
    simp [hc]
  have hin : expected D inE ≤ t * (1 / a) := by
    have he (e) (h : e ∈ inE) : e.2 = v := by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp h
      exact (((arcs Prod.fst).mem_incident.mp h₁).resolve_left h₂)
    refine (estimate inE (fun e => (c e.1).val) (Z ∩ G.neighborSet v.val) ha hm ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (ht _ v.2) (one_div_pos.mpr ha).le)
    · intro e h hp
      exact ⟨(c e.1).2, he e h ▸ (hadj _ _ hp).symm⟩
    · intro e he' f hf h
      exact Prod.ext (c.injective (Subtype.ext h)) ((he e he').trans (he f hf).symm)
  exact (sum_filter_add_sum_filter_not E (fun e => e.1.1 = v)
    (fun e => D.mass e.1 e.2)).symm.le.trans (add_le_add hout hin)

private theorem internal_estimate {k : ℝ} {M : ℕ}
    (hd : Disjoint R Z) (ha : 0 < a) (hk : 0 ≤ k)
    (hm : ∀ j v, D.mass j v ≤ 1 / a)
    (hadj : ∀ j v, 0 < D.mass j v → G.Adj (c j).val v.val)
    (hsmall : ∀ Y : Set V, Y.ncard ≤ (d + 1) * M →
      ((G.induce Y).edgeSet.ncard : ℝ) ≤ k * Y.ncard)
    (X : Finset R) (hx : X.card ≤ M) :
    expected D ((arcs Prod.fst).inside X) ≤ k * (d + 1 : ℝ) * (1 / a) * X.card := by
  let S : Set (Index R d) := (↑X : Set R) ×ˢ (Set.univ : Set (Fin d))
  let Y : Set V := Subtype.val '' (↑X : Set R) ∪ (fun j => (c j).val) '' S
  have hc : Y.ncard ≤ (d + 1) * X.card := by
    refine (Set.ncard_union_le _ _).trans
      ((Nat.add_le_add Set.ncard_image_le Set.ncard_image_le).trans ?_)
    unfold S
    rw [Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_univ, Nat.card_fin]
    exact le_of_eq (by ring)
  let T : Set (Sym2 V) := Sym2.map (Subtype.val : Y → V) '' (G.induce Y).edgeSet
  let p := fun e : Index R d × R => s((c e.1).val, e.2.val)
  have he : expected D ((arcs Prod.fst).inside X) ≤ T.ncard * (1 / a) := by
    refine estimate _ p T ha hm ?_ ?_
    · intro e he hpos
      obtain ⟨hl, hr⟩ := (arcs Prod.fst).mem_inside.mp he
      let z : Y := ⟨(c e.1).val, Or.inr ⟨e.1, ⟨hl, Set.mem_univ _⟩, rfl⟩⟩
      let x : Y := ⟨e.2.val, Or.inl ⟨e.2, hr, rfl⟩⟩
      exact ⟨s(z, x), hadj _ _ hpos, rfl⟩
    · intro e _ f _ hef
      rcases Sym2.eq_iff.mp hef with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Prod.ext (c.injective (Subtype.ext h₁)) (Subtype.ext h₂)
      · exact (hd.symm.ne_of_mem (c e.1).2 f.2.2 h₁).elim
  have hsize := hsmall Y (hc.trans (Nat.mul_le_mul_left _ hx))
  have hs : (T.ncard : ℝ) ≤ k * ((d + 1 : ℝ) * X.card) := by
    refine (Nat.cast_le.mpr Set.ncard_image_le).trans (hsize.trans ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hk
  exact he.trans ((mul_le_mul_of_nonneg_right hs (one_div_pos.mpr ha).le).trans_eq (by ring))

/-- A loopless oriented multigraph whose trial indices remember distinct
length-two paths, one for each of the owner's d slots. -/
structure Links (G : SimpleGraph V) (R Z : Set V) (d : ℕ) where
  connector : Index R d ↪ Z
  head : Index R d → R
  first : ∀ j, G.Adj j.1.val (connector j).val
  second : ∀ j, G.Adj (connector j).val (head j).val
  distinct : ∀ j, head j ≠ j.1

namespace Links

variable (L : Links G R Z d)

def incident (v : R) : Finset (Index R d) :=
  univ.filter fun j => j.1 = v ∨ L.head j = v

def internal (X : Finset R) : Finset (Index R d) :=
  univ.filter fun j => j.1 ∈ X ∧ L.head j ∈ X

theorem owned (v : R) :
    (univ.filter fun j : Index R d => j.1 = v).card = d := by
  have he : (univ.filter fun j : Index R d => j.1 = v) =
      univ.image (fun i : Fin d => (v, i)) := by
    ext j
    simp [Prod.ext_iff, eq_comm]
  rw [he, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

theorem degree_lower (v : R) : d ≤ (L.incident v).card := by
  exact (owned (d := d) v).symm.le.trans (card_le_card
    (fun _ h => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp h).2⟩))

end Links

/-- Assign connectors and thin the independent second endpoints.
The degree and induced-edge bounds count parallel edges with multiplicity. -/
theorem select_links {a b k t B : ℝ} {M : ℕ}
    (hd : Disjoint R Z) (hb : 0 < b) (ha : 0 < a) (hk : 0 ≤ k)
    (hl : ∀ u ∈ R, d * b ≤ ((Z ∩ G.neighborSet u).ncard : ℝ))
    (hr : ∀ z ∈ Z, ((R ∩ G.neighborSet z).ncard : ℝ) ≤ b)
    (hmin : ∀ z ∈ Z, a + 1 ≤ ((R ∩ G.neighborSet z).ncard : ℝ))
    (hmax : ∀ x ∈ R, ((Z ∩ G.neighborSet x).ncard : ℝ) ≤ t)
    (hB : 1 ≤ B) (hdeg : d + t * (1 / a) ≤ B)
    (hkd : k * (d + 1 : ℝ) * (1 / a) ≤ threshold B)
    (hsmall : ∀ Y : Set V, Y.ncard ≤ (d + 1) * M →
      ((G.induce Y).edgeSet.ncard : ℝ) ≤ k * Y.ncard) :
    ∃ L : Links G R Z d,
      (∀ v, d ≤ (L.incident v).card ∧ ((L.incident v).card : ℝ) ≤ 100 * B) ∧
      (∀ X : Finset R, X.card ≤ M → (L.internal X).card ≤ 2 * X.card) := by
  obtain ⟨c, hc⟩ := assign_connectors hb hl hr
  have hp (j) : 0 < (candidates G c j).ncard :=
    Nat.cast_pos.mp (ha.trans_le (candidates_lower c hmin j))
  let D := distribution c G hp
  have hm (j v) : D.mass j v ≤ 1 / a := by
    simp only [D, distribution]
    split
    · exact one_div_le_one_div_of_le ha (candidates_lower c hmin j)
    · exact (one_div_pos.mpr ha).le
  have hmem (j v) (hv : 0 < D.mass j v) : v ∈ candidates G c j := by
    by_contra hn
    simp [D, distribution, hn] at hv
  have hadj (j v) (hv : 0 < D.mass j v) : G.Adj (c j).val v.val := (hmem _ _ hv).1
  obtain ⟨u, hpos, hu, hx⟩ := trials D Prod.fst (M := M) hB
    (fun v => (incident_estimate ha hm hadj hmax v).trans hdeg)
    (fun X hX => (internal_estimate hd ha hk hm hadj hsmall X hX).trans
      (mul_le_mul_of_nonneg_right hkd (Nat.cast_nonneg _)))
  let L : Links G R Z d :=
    ⟨c, u, hc, fun j => hadj _ _ (hpos j), fun j => (hmem _ _ (hpos j)).2⟩
  exact ⟨L, fun v => ⟨L.degree_lower v, hu v⟩, hx⟩

end Chvatal.Cells
