import Chvatal.Join.Prepare
import Chvatal.Join.Lift

/-!
# Selection with ordinary lists (Section 4.4)

The first two conclusions are unconditional. The power conclusion
uses exactly the matching-transfer statement `Transfer` from the
leaves case of Section 3.4. The integer threshold `Ready` and the
power constant `Recovery` are chosen separately, so the latter
is uniform in both requested integer bounds and the factor degree.
-/

namespace Chvatal.Join.Sample

open Finset ShortTrees SimpleGraph
open scoped Classical

noncomputable section

universe u v w

variable {p c c' d : ℝ} {ℓ f Q ρ t k a : ℕ}

def Recovery (p c c' : ℝ) (k a : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {d : ℝ},
    (d = 3/4 ∨ d = 1/2) → Power G d c → T ≤ G → T.IsTree →
    (∀ v, (T.neighborSet v).ncard ≤ 3 + a) →
    ∃ H : Finset (Finset (V × V)), Bundle k (rate p / 4) H ∧
      ∀ A : Finset V, (∀ v ∉ A, (T.neighborSet v).ncard = 1) →
        (∀ M ∈ H, p^2 / 2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power (G.induce (↑A : Set V)) (d - 1/4) c'

structure Extra (p c c' : ℝ) (ℓ : ℕ) : Prop where
  data : ∃ k a : ℕ, ℓ ≤ k ∧ (∀ r : ℕ, k ≤ r →
    2 * Real.exp (rate p / 4 * r) ≤ Real.exp (rate p * r / 2)) ∧
    1 ≤ p / 2 * a ∧ Recovery.{u} p c c' k a

theorem extra (hp : 0 < p) (hp' : p ≤ 1) (hcut : Transfer.{u} c) (ℓ : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ Extra.{u} p c c' ℓ := by
  obtain ⟨k, hk, hs⟩ := cut_length hp ℓ
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / p)
  obtain ⟨c', hc, hh⟩ := hcut (3 + a) k (p ^ 2 / 2) (rate p / 4) (by positivity)
    (by nlinarith) (div_pos (rate_pos hp) (by norm_num))
  exact ⟨c', hc, ⟨k, a, hk, hs, by linarith [(div_lt_iff₀ hp).mp ha], hh⟩⟩

variable {V : Type u} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}

/-- One graph after the first enlargement. Construct a tree whose
non-leaves must be retained, and then choose the matching tests. -/
theorem screen (recov : Recovery.{u} p c c' k a)
    (ha : 1 ≤ p / 2 * a) (hq : 1 ≤ Q) (hf : 0 < f)
    {Y : Finset V} (hne : Y.Nonempty) (ht : Tough (G.induce (↑Y : Set V)) Q)
    (hs : F ≤ G) (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hin : ∀ x, p / 2 * f ≤ ((F.neighborSet x ∩ (↑Y : Set V)).ncard : ℝ))
    (hd : d = 3/4 ∨ d = 1/2) (hpow : Power G d c) :
    ∃ H : Finset (Finset (V × V)), Bundle k (rate p / 4) H ∧
      ∀ A : Finset V, Y ⊆ A → (∀ M ∈ H, p^2 / 2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power (G.induce (↑A : Set V)) (d - 1/4) c' := by
  have hmin : ∀ v ∉ (↑Y : Set V), f ≤ (F.neighborSet v ∩ (↑Y : Set V)).ncard * a := by
    intro v _
    have hc : (f : ℝ) ≤ ((F.neighborSet v ∩ (↑Y : Set V)).ncard : ℝ) * a := by
      linarith only [mul_le_mul_of_nonneg_right (hin v) (Nat.cast_nonneg a),
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg f)]
    exact_mod_cast hc
  obtain ⟨T, hT, htree, _, _, hlow, hleaf⟩ :=
    ht.extend_by_leaves hq hne hf hs (fun v ↦ (hdeg v).le) hmin
  have hout : ∀ v ∉ Y, (T.neighborSet v).ncard = 1 := by
    intro v hv
    obtain ⟨x, _, he⟩ := hleaf v hv
    rw [he, Set.ncard_singleton]
  have hb : ∀ v, (T.neighborSet v).ncard ≤ 3 + a := by
    intro v
    by_cases hv : v ∈ Y
    · exact hlow v hv
    · rw [hout v hv]
      omega
  obtain ⟨H, hh, h⟩ := recov hd hpow hT htree hb
  exact ⟨H, hh, fun A hA ↦ h A (fun v hv ↦ hout v (fun hy ↦ hv (hA hy)))⟩

variable {I : Type v} [Fintype I] {B : Type w} [Fintype B] {Z : B → Type u}
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V}
    {S : I → Finset V} {n : I → ℕ}

def Powers (G : SimpleGraph V) (e : ∀ i, Z i ↪ V) (Y : Finset V)
    (d : B → ℝ) (c' : ℝ) : Prop :=
  ∀ i, Power ((G.comap (e i)).induce (↑(part (e i) Y) : Set (Z i))) (d i - 1/4) c'

omit [Fintype B] in
lemma local_screen (hp : 0 < p) (recov : Recovery.{u} p c c' k a)
    (ha : 1 ≤ p / 2 * a) (hq : 1 ≤ Q) (hf : 0 < f)
    (h : Setup G F e S n ℓ f t) {P Y : Finset V}
    (hPY : P ⊆ Y) (hp' : Balanced p S n P) (hy : Good G e Y Q ρ)
    (i : B) (hd : d = 3/4 ∨ d = 1/2) (hpow : Power (G.comap (e i)) d c) :
    ∃ H : Finset (Finset (Z i × Z i)), Bundle k (rate p / 4) H ∧
      ∀ A : Finset (Z i), part (e i) Y ⊆ A →
        (∀ M ∈ H, p^2 / 2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power ((G.comap (e i)).induce (↑A : Set (Z i))) (d - 1/4) c' := by
  let F' := F.comap (e i)
  have hs : F' ≤ G.comap (e i) := fun _ _ he ↦ h.sub he
  have he : ∀ v, (F'.neighborSet v).ncard = f :=
    fun v ↦ (h.parts.degree_all h.sub i v).trans (h.degree _)
  have hin : ∀ v, p / 2 * f ≤
      ((F'.neighborSet v ∩ (↑(part (e i) Y) : Set (Z i))).ncard : ℝ) := by
    intro v
    unfold F'
    rw [h.parts.degree h.sub]
    refine (hp'.incoming h.factLists h.degree (e i v)).trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_))
    exact fun _ hx ↦ ⟨hx.1, hPY hx.2⟩
  have hn : (part (e i) Y).Nonempty := by
    have ho := h.order i
    obtain ⟨v⟩ : Nonempty (Z i) := (Nat.card_pos_iff.mp (by omega)).1
    have hb := lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.mpr hf)) (hin v)
    obtain ⟨x, _, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hb).ne'
    exact ⟨x, hx⟩
  exact screen recov ha hq hf hn (hy i).1 hs he hin hd hpow

/-- Parts (i) and (ii), for all disjoint components together. -/
theorem select (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (h : Setup G F e S n ℓ f t) :
    ∃ Y : Finset V, Good G e Y Q ρ ∧ ListBounds p S n Y := by
  obtain ⟨P, Y, hy, hb, hg, hu⟩ := prepare hp hp' scale hr h
  have hh := final_bounds hp scale.margin h.ordinary hb hb hy hg
  rw [union_eq_left.mpr hy] at hh
  exact ⟨Y, hu Y (Subset.refl _), hh⟩

/-- All three conclusions for disjoint graphs, with a common constant
in the power bound. Each part can use its own allowed exponent. -/
theorem select_power (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (h : Setup G F e S n ℓ f t)
    (hf : ℓ ≤ f) (hQ : 1 ≤ Q) (hc : Extra.{u} p c c' ℓ)
    (d : B → ℝ) (hd : ∀ i, d i = 3/4 ∨ d i = 1/2)
    (hpow : ∀ i, Power (G.comap (e i)) (d i) c) :
    ∃ Y : Finset V, Good G e Y Q ρ ∧ ListBounds p S n Y ∧ Powers G e Y d c' := by
  obtain ⟨k, a, hk, hs, ha, recov⟩ := hc.data
  obtain ⟨P, Y, hy, hb, hg, hu⟩ := prepare hp hp' scale hr h
  choose H hh himp using fun i ↦ local_screen hp recov ha hQ (scale.pos.trans hf)
    h hy hb (hu Y (Subset.refl _)) i (hd i) (hpow i)
  obtain ⟨U, hU, hkeep⟩ := second_bundle hp hp' scale h.ordinary hk hs (h.parts.combine hh)
  refine ⟨_, hu (Y ∪ U) subset_union_left, final_bounds hp scale.margin h.ordinary hb hU hy hg, ?_⟩
  intro i
  apply himp i _ (part_mono _ subset_union_left)
  intro M hm
  have he := hkeep (Y ∪ U) subset_union_right (liftMatch (e i) M)
    (mem_bundles.mpr ⟨i, M, hm, rfl⟩)
  rw [lift_card, lift_keep, lift_card] at he
  exact he

end

end Chvatal.Join.Sample
