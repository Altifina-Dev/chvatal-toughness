import Mathlib.Data.Set.Card
import Chvatal.Groups.Estimate

/-!
# Counting possible centers and satellites

The two cases record whether the specified vertex occurs in the center
or in a satellite. Each envelope is a union of images of finite sets, so
representations of the same group need not be unique.
-/

namespace Chvatal.Groups

open Finset
open scoped Classical

variable {V I L : Type*}

theorem union_bound (T : Finset I) (F : I → Finset L) {x y : ℝ} (hy : 0 ≤ y)
    (ht : (T.card : ℝ) ≤ x) (h : ∀ i ∈ T, ((F i).card : ℝ) ≤ y) :
    ((T.biUnion F).card : ℝ) ≤ x * y := by
  calc
    _ ≤ ∑ i ∈ T, ((F i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ T, y := sum_le_sum h
    _ = (T.card : ℝ) * y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ x * y := mul_le_mul_of_nonneg_right ht hy

abbrev Family (V : Type*) := ℕ → Finset (Set V)
abbrev Lists (V : Type*) := ℕ → Set V → Set V

noncomputable def through (F : Family V) (r : ℕ) (v : V) :=
  {U ∈ F r | v ∈ U}

noncomputable def touching [Finite V] (F : Family V) (R : Lists V)
    (b : ℕ) (D : Set V) :=
  D.toFinite.toFinset.biUnion fun v ↦ {U ∈ F b | v ∈ R b U}

def glue (U : Set V) (S : Finset (Set V)) := U ∪ ⋃ W ∈ S, W

variable {F : Family V} {R : Lists V} {K A B : ℝ} {a b m J : ℕ}

structure Good (F : Family V) (R : Lists V) (K A B : ℝ) (r : ℕ) : Prop where
  groups : ∀ v, ((through F r v).card : ℝ) ≤ cap K r
  length : ∀ U ∈ F r, ((R r U).ncard : ℝ) ≤ A * r
  uses : ∀ v, (#{U ∈ F r | v ∈ R r U} : ℝ) ≤ B * cap K r

variable [Finite V]

lemma Good.candidates (h : Good F R K A B b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {D : Set V} {x : ℝ} (hd : (D.ncard : ℝ) ≤ x) :
    ((touching F R b D).card : ℝ) ≤ x * (B * cap K b) := by
  refine union_bound _ _ (mul_nonneg hB (cap_nonneg hK _)) ?_ (fun v _ ↦ h.uses v)
  rwa [← Set.ncard_eq_toFinset_card]

lemma hit {U : Set V} {D : Set V} (hu : U ∈ F b) (h : (D ∩ R b U).Nonempty) :
    U ∈ touching F R b D := by
  obtain ⟨v,hv,he⟩ := h
  exact mem_biUnion.mpr ⟨v, by simpa using hv, mem_filter.mpr ⟨hu,he⟩⟩

noncomputable def centerCase (F : Family V) (R : Lists V) (a b m : ℕ) (v : V) :=
  (through F a v).biUnion fun U ↦
    ((touching F R b (R a U)).powersetCard m).image (glue U)

noncomputable def leafCase (F : Family V) (R : Lists V) (a b m : ℕ) (v : V) :=
  (through F b v).biUnion fun W ↦
    (touching F R a (R b W)).biUnion fun U ↦
      ((touching F R b (R a U)).powersetCard (m-1)).image (fun S ↦ glue U (insert W S))

omit [Finite V] in
private lemma selection {H : Finset I} {k : ℕ} (f : Finset I → L)
    (h : Rule J a b m) (hk : k = m ∨ k = m - 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hH : (H.card : ℝ) ≤ A * a * (B * cap K b)) :
    (((H.powersetCard k).image f).card : ℝ) ≤
      (6 * (A * B * J) * (b : ℝ)^3 * cap K b)^k := by
  have hb' := cap_nonneg hK b
  let x := 2 * (A * B * J) * (b : ℝ)^3 * cap K b
  have h3 : 6 * (A * B * J) * (b : ℝ)^3 * cap K b = 3 * x := by unfold x; ring
  rw [h3]
  have hc : ((H.powersetCard k).image f).card ≤ H.card.choose k :=
    card_image_le.trans (card_powersetCard k H).le
  apply (Nat.cast_le.mpr hc).trans
  apply choose_bound (by unfold x; positivity)
  intro hne
  have hle : m ≤ 2*k := by omega
  have ha : a ≤ 2*k*J*b^3 :=
    h.upper.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right J hle))
  have ha' : (a : ℝ) ≤ 2*k*J*(b : ℝ)^3 := by exact_mod_cast ha
  apply hH.trans
  calc
    _ ≤ A * (2*k*J*(b : ℝ)^3) * (B * cap K b) := by gcongr
    _ = k * x := by unfold x; ring

theorem envelope_bound (h : Rule J a b m) (hj : 1 ≤ J)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 < K) (hKL : 10^10 * (A * B * J) ≤ K)
    (ha : Good F R K A B a) (hb : Good F R K A B b) (v : V) :
    ((centerCase F R a b m v ∪ leafCase F R a b m v).card : ℝ) ≤
      cap K (a + m * b) * (1 / (4 * (b : ℝ)^2)) := by
  let d := 6 * (A * B * J) * (b : ℝ)^3 * cap K b
  have ha' := cap_nonneg hK.le a
  have hb' := cap_nonneg hK.le b
  have hd : 0 ≤ d := by unfold d; positivity
  have h1 : ((centerCase F R a b m v).card : ℝ) ≤ cap K a * d^m := by
    refine union_bound _ _ (by positivity) (ha.groups v) ?_
    intro U hU
    exact selection _ h (.inl rfl) hA hB hK.le
      (hb.candidates hK.le hB (ha.length U (mem_filter.mp hU).1))
  have h2 : ((leafCase F R a b m v).card : ℝ) ≤
      cap K b * (A * b * (B * cap K a) * d^(m - 1)) := by
    refine union_bound _ _ (by positivity) (hb.groups v) ?_
    intro W hW
    refine union_bound _ _ (by positivity)
      (ha.candidates hK.le hB (hb.length W (mem_filter.mp hW).1)) ?_
    intro U hU
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hU
    exact selection _ h (.inr rfl) hA hB hK.le
      (hb.candidates hK.le hB (ha.length U (mem_filter.mp he).1))
  have hs : A * B * b * cap K b ≤ d := by
    have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast h.positive
    have hj1 : 1 ≤ (J : ℝ) := by exact_mod_cast hj
    have hx : (b : ℝ) ≤ 6 * (J : ℝ) * (b : ℝ)^3 :=
      (le_self_pow₀ hb1 (by decide : (3 : ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    unfold d
    calc
      _ ≤ A * B * (6 * (J : ℝ) * (b : ℝ)^3) * cap K b := by gcongr
      _ = _ := by ring
  have h3 : ((leafCase F R a b m v).card : ℝ) ≤ cap K a * d^m := by
    apply h2.trans
    calc
      _ = cap K a * (A * B * b * cap K b) * d^(m - 1) := by ring
      _ ≤ cap K a * d * d^(m - 1) := by gcongr
      _ = _ := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ m from h.many)]
  have he : ((centerCase F R a b m v ∪ leafCase F R a b m v).card : ℝ) ≤
      ((centerCase F R a b m v).card : ℝ) + (leafCase F R a b m v).card := by
    exact_mod_cast card_union_le _ _
  apply le_trans _ (merge_estimate hK (by positivity) hKL h hj)
  change _ ≤ 2 * cap K a * d^m
  linarith only [h1,h3,he]

end Chvatal.Groups
