import Chvatal.Join.Tails

/-!
# Mixing ordinary lists with a second family of tests

Keep the original length when a list extends outside the ambient
vertex set. The part inside the graph needs a lower bound precisely
when its size reaches one two-thousandth of that length.
-/

namespace Chvatal.Join.Sample

open Finset LocalLemma
open scoped Classical

noncomputable section

universe u v w

variable {V : Type u} {I : Type v} {J : Type w} [Fintype I] [Fintype J] [DecidableEq V]
    {p : ℝ} {ℓ : ℕ}

def tests (S : I → Finset V) (n : I → ℕ) (x : V) (r : ℕ) :=
  (testsAt S x).filter (fun i ↦ n i = r)

structure Ordinary (ℓ : ℕ) (S : I → Finset V) (n : I → ℕ) : Prop where
  size : ∀ i, (S i).card ≤ n i
  long : ∀ i, ℓ ≤ n i
  incidence : ∀ x r, (tests S n x r).card ≤ r ^ 4

def Balanced (p : ℝ) (S : I → Finset V) (n : I → ℕ) (P : Finset V) : Prop :=
  ∀ i, (((S i) ∩ P).card : ℝ) ≤ 2 * p * n i ∧
    ((n i : ℝ) ≤ 2000 * (S i).card → p * (S i).card / 2 ≤ (((S i) ∩ P).card : ℝ))

def ordinaryBad (p : ℝ) (S : Finset V) (n : ℕ) (b : Bool) : Set (V → Bool) :=
  if b then {u | 2 * p * n < ((selected S u).card : ℝ)}
  else {u | (n : ℝ) ≤ 2000 * S.card ∧ ((selected S u).card : ℝ) < p * S.card / 2}

omit [DecidableEq V] in
lemma selected_eq (S : Finset V) {u v : V → Bool} (h : ∀ x ∈ S, u x = v x) :
    selected S u = selected S v :=
  filter_congr (fun _ hx ↦ by rw [h _ hx])

omit [DecidableEq V] in
lemma ordinary_depends (S : Finset V) (n : ℕ) (b : Bool) :
    Depends (ordinaryBad p S n b) S := by
  intro u v he
  cases b <;> simp only [ordinaryBad, Bool.false_eq_true, ite_false, ite_true, Set.mem_ofPred_eq,
    selected_eq S he]

lemma selected_inter [Fintype V] (S : Finset V) (u : V → Bool) :
    S ∩ selected univ u = selected S u := by
  ext x
  simp [selected]

lemma ordinary_bound [Fintype V] (hp : 0 < p) (hp' : p ≤ 1) (S : Finset V)
    (n : ℕ) (hs : S.card ≤ n) (b : Bool) :
    (coins V hp hp').law.prob (ordinaryBad p S n b) ≤ light p n := by
  cases b
  · by_cases h : (n : ℝ) ≤ 2000 * S.card
    · exact ((coins V hp hp').law.mono (fun _ hu ↦ hu.2)).trans (lower hp hp' S n h)
    · have he : ordinaryBad p S n false = ∅ := by ext; simp [ordinaryBad, h]
      rw [he, Law.empty]
      exact (Real.exp_pos _).le
  · exact upper hp hp' S n hs

lemma test_bound {S : I → Finset V} {n : I → ℕ}
    (h : Ordinary ℓ S n)
    (hbulk : ∀ r : ℕ, ℓ ≤ r → 4 * (r : ℝ)^4 ≤ Real.exp (rate p * r / 2))
    {A : J → Finset V} {m : J → ℕ}
    (hcharge : ∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate p * r / 2))
    (x : V) (r : ℕ) :
    ((tests (Sum.elim (fun i : I × Bool ↦ S i.1) A)
      (Sum.elim (fun i : I × Bool ↦ n i.1) m) x r).card : ℝ) ≤ Real.exp (rate p * r / 2) := by
  let B := tests S n x r
  let D := tests A m x r
  have he : tests (Sum.elim (fun i : I × Bool ↦ S i.1) A)
      (Sum.elim (fun i : I × Bool ↦ n i.1) m) x r =
        (B ×ˢ (univ : Finset Bool)).disjSum D := by
    ext z
    cases z <;> simp [tests, testsAt, B, D]
  have hb : 4 * (B.card : ℝ) ≤ Real.exp (rate p * r / 2) := by
    by_cases hr : ℓ ≤ r
    · have hl : (B.card : ℝ) ≤ (r : ℝ)^4 := by exact_mod_cast h.incidence x r
      exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 4)).trans (hbulk r hr)
    · have he' : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hr ((mem_filter.mp hi).2 ▸ h.long i)
      rw [he', card_empty, Nat.cast_zero, mul_zero]
      exact (Real.exp_pos _).le
  have hd : 2 * (D.card : ℝ) ≤ Real.exp (rate p * r / 2) := hcharge _ _
  rw [he, card_disjSum, card_product, card_univ, Fintype.card_bool]
  push_cast
  linarith

/-- A common cutoff for both sampling steps, independent of all graph
sizes, lists, factor degrees and toughness parameters. -/
structure Scale (hp : 0 < p) (hp' : p ≤ 1) (ℓ : ℕ) : Prop where
  pos : 1 ≤ ℓ
  margin : 2 ≤ p * ℓ
  lists : ∀ T j : ℕ, ℓ ≤ T → 0 < j →
    2 * (100 * (T : ℝ) * (10^16 * (T : ℝ)^2)^(2*j-1)) ≤
      Real.exp (rate p * (T * j : ℕ) / 2)
  choose : ∀ {V : Type u} {I : Type v} {J : Type w}
    [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    {S : I → Finset V} {n : I → ℕ}, Ordinary ℓ S n →
    ∀ (bad : J → Set (V → Bool)) (A : J → Finset V) (m : J → ℕ),
      (∀ j, Depends (bad j) (A j)) →
      (∀ j, ℓ ≤ m j) → (∀ j, (A j).card ≤ 2 * m j) →
      (∀ j, (coins V hp hp').law.prob (bad j) ≤ light p (m j)) →
      (∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate p * r / 2)) →
      ∃ u : V → Bool, Balanced p S n (selected univ u) ∧ ∀ j, u ∉ bad j

theorem scale (hp : 0 < p) (hp' : p ≤ 1) : ∃ ℓ, Scale.{u,v,w} hp hp' ℓ := by
  obtain ⟨k, hk, hbulk, hlist⟩ := incidence_threshold hp
  obtain ⟨l, hl⟩ := sampling.{max v w,u,0} (rate_pos hp)
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / p)
  let m₀ := max k (max l d)
  have hk' : k ≤ m₀ := le_max_left _ _
  have hl' : l ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hd' : d ≤ m₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hd'' := (div_le_iff₀ hp).mp (hd.le.trans (Nat.cast_le.mpr hd'))
  refine ⟨m₀, hk.trans hk', by linarith, fun T j h ↦ hlist T j (hk'.trans h), ?_⟩
  intro V I J _ _ _ _ S n h bad A m hdep hlen hs hprob hfreq
  let B : I × Bool ⊕ J → Set (V → Bool) :=
    Sum.elim (fun i ↦ ordinaryBad p (S i.1) (n i.1) i.2) bad
  let X : I × Bool ⊕ J → Finset V := Sum.elim (fun i ↦ S i.1) A
  let N : I × Bool ⊕ J → ℕ := Sum.elim (fun i ↦ n i.1) m
  have hc : ∀ z, Depends (B z) (X z) := by
    rintro (i | j)
    · exact ordinary_depends _ _ _
    · exact hdep j
  have hmin : ∀ z, l ≤ N z := by
    rintro (i | j)
    · exact hl'.trans (h.long i.1)
    · exact hl'.trans (hlen j)
  have hsz : ∀ z, (X z).card ≤ 2 * N z := by
    rintro (i | j)
    · exact (h.size _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    · exact hs j
  have hb : ∀ z, (coins V hp hp').law.prob (B z) ≤ light p (N z) := by
    rintro (i | j)
    · exact ordinary_bound hp hp' _ _ (h.size _) _
    · exact hprob j
  obtain ⟨_, u, hu⟩ := hl (coins V hp hp') B X N hc hmin hsz hb
    (test_bound h (fun r hr ↦ hbulk r (hk'.trans hr)) hfreq)
  refine ⟨u, ?_, fun j ↦ hu (.inr j)⟩
  intro i
  rw [selected_inter]
  exact ⟨le_of_not_gt (hu (.inl (i, true))),
    fun h ↦ le_of_not_gt (fun he ↦ hu (.inl (i, false)) ⟨h, he⟩)⟩

end

end Chvatal.Join.Sample
