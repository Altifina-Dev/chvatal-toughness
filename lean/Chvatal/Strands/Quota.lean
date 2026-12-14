import Chvatal.Strands
import Chvatal.LocalHall.Restriction

/-!
# Empty prescriptions on a core

The target in the restricted graph is the entire vertex set. Each end
position consumes at least one name, so a quota on names also bounds
the number of end positions, even at singletons.
-/

noncomputable section

namespace Chvatal.Strands

open SimpleGraph Filter LocalHall Finset Rotations
open scoped Classical

universe v

variable {V : Type v} [Fintype V] {A : Set V} {G F : SimpleGraph V}
    {β γ : ℝ} {f u t M : ℕ}

omit [Fintype V] in
lemma map_reachable (H : SimpleGraph A) (x : A) :
    {z | (H.map (Function.Embedding.subtype A)).Reachable x.val z} ⊆
      Subtype.val '' {z | H.Reachable x z} := by
  intro z hz
  change (H.map (Function.Embedding.subtype A)).Reachable x.val z at hz
  rw [reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact ⟨x, Reachable.rfl, rfl⟩
  | tail _ e ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    obtain ⟨b, c, hb, he, rfl⟩ := (map_adj (Function.Embedding.subtype A) H _ _).mp e
    obtain rfl : b = a := Subtype.ext he
    exact ⟨c, Reachable.trans ha hb.reachable, rfl⟩

lemma test_covers (q : ShortQuota.{v} β γ t f u M) (sub : F ≤ G)
    (he : Expands G A t) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hs : ∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤
      γ * f * S.card) : TestCovers G A u := by
  intro tests size freq
  let convertTest (B : Set V) := test A B.toFinset
  let T := tests.toFinset.image convertTest
  have small : ∀ X ∈ T, X.card ≤ u := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
    refine (test_size _ _).trans ?_
    rw [← Set.ncard_eq_toFinset_card']
    exact (size B (Set.mem_toFinset.mp hB)).2
  have few (x : A) : #{X ∈ T | x ∈ X} ≤ u^2 := by
    have hh : (↑(T.filter fun X ↦ x ∈ X) : Set (Finset A)) ⊆
        convertTest '' {B | B ∈ tests ∧ x.val ∈ B} := by
      intro X hX
      obtain ⟨hX, hx⟩ := mem_filter.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
      exact ⟨B, ⟨Set.mem_toFinset.mp hB, Set.mem_toFinset.mp ((test_mem _ _).mp hx)⟩, rfl⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hh).trans (le_trans Set.ncard_image_le (freq x.val))
  obtain ⟨N, _, _, x, H, cover, quota, short⟩ :=
    q (F := F.induce A) (H := G.induce A) (A := target A A) (P := ⊥) (d := fun _ ↦ 2) T
      (fun _ _ h ↦ sub h) bot_le (by simp) (by simp) (by simp) (by simp) (by simp)
      (restrict_expansion he Set.Subset.rfl) (fun v ↦ (restrict_degree _).trans (hdeg _))
      (fun v ↦ (hl _).trans (Nat.cast_le.mpr (restrict_lower Set.Subset.rfl v)))
      (restrict_sparse hs) small few
  let e := Function.Embedding.subtype A
  have degree (a : A) :
      ((H.map e).neighborSet (e a)).ncard + {n | x n = a}.ncard = 2 := by
    rw [neighborSet_map, Set.ncard_image_of_injective _ e.injective]
    exact cover.count a
  refine ⟨H.map e, map_induced_le cover.sub, ?_, map_acyclic e cover.acyclic, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨c, _, _, rfl, _⟩ := (map_adj e H _ _).mp hab
    exact c.property
  · intro a
    by_cases ha : a ∈ A
    · exact (Nat.le_add_right _ _).trans_eq (degree ⟨a, ha⟩)
    · rw [show (H.map e).neighborSet a = ∅ from map_empty ha, Set.ncard_empty]
      decide
  · intro a ha
    exact (Set.ncard_le_ncard (map_reachable H ⟨a, ha⟩)).trans
      (le_trans Set.ncard_image_le (short _))
  · intro B hB
    have hq := quota (convertTest B) (mem_image_of_mem _ (Set.mem_toFinset.mpr hB))
    have hh : B ∩ tips (H.map e) A ⊆
        (fun n ↦ (x n).val) '' {n | x n ∈ convertTest B} := by
      rintro a ⟨ha, ha', low⟩
      let z : A := ⟨a, ha'⟩
      have hd := degree z
      change ((H.map e).neighborSet (e z)).ncard ≤ 1 at low
      have pn : 0 < {n | x n = z}.ncard := by omega
      obtain ⟨n, hn⟩ := (Set.ncard_pos (Set.toFinite _)).mp pn
      change x n = z at hn
      refine ⟨n, ?_, congrArg Subtype.val hn⟩
      change x n ∈ convertTest B
      rw [hn]
      exact (test_mem _ _).mpr (Set.mem_toFinset.mpr ha)
    exact (Set.ncard_le_ncard hh).trans (le_trans Set.ncard_image_le (Nat.le_floor hq))

theorem prepare_from_quota {β : ℝ} (hb : 0 < β) :
    ∀ᶠ t : ℕ in atTop, 1 < t ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ ≤ γ₀ →
    ∀ᶠ m : ℕ in atTop, quotaSize m ≤ m ∧
      (Cells.moduleScale m : ℝ) ^ (0.09 : ℝ) ≤ leafCount t (Cells.moduleScale m) ∧
      ∀ {V : Type v} [Fintype V] {G F : SimpleGraph V} {A W : Set V} {f M : ℕ},
      m ≤ M → ShortQuota.{v} β γ t f (quotaSize m) M →
      F ≤ G → Disjoint A W → 0 < f → Expands G A t → (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ v, β * (f : ℝ) ≤ (A ∩ F.neighborSet v).ncard) →
      (∀ v, β * (f : ℝ) ≤ (W ∩ F.neighborSet v).ncard) →
      (∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) →
      Nonempty (Prepared G F A W t m) := by
  filter_upwards [prepare hb] with t ht
  obtain ⟨ht, γ₀, hg, ha⟩ := ht
  refine ⟨ht, γ₀, hg, fun γ hγ ↦ ?_⟩
  filter_upwards [ha γ hγ] with m hm
  refine ⟨hm.1, hm.2.1, ?_⟩
  intro V _ G F A W f M hM q sub apart hf he deg a w sparse
  exact hm.2.2 sub apart hf deg a w (by
    intro X hX
    classical
    have hS := sparse X.toFinset (by rw [← Set.ncard_eq_toFinset_card']; exact hX.trans hM)
    rwa [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] at hS)
    (test_covers q sub he deg a sparse)

end Chvatal.Strands
