import Chvatal.Strands.Search

/-!
# Many positions for the second end

The level sets are disjoint by construction. The final estimate is
stated without division, so all counting is over the natural numbers.
-/

namespace Chvatal.Strands.Search

open SimpleGraph

variable {V : Type*} [Finite V] {G B K : SimpleGraph V} {x : V} {i j d : ℕ}
    {R L A : Set V} {S : Search G B K x A j d}

lemma Layer.step (h : S.Layer i R L) (hi : i < j) : ∃ U, S.Layer (i+1) (R ∪ L) U := by
  choose H T traces track using fun z : L ↦ h.seq z z.property
  let Z := insert x (R ∪ L) ∪ {v | ∃ a : L, v ∈ forbidden (H a) x}
  have bound : Z.ncard ≤ 1 + 3 * L.ncard :=
    forbid_count H x h.small (fun z ↦ (traces z).state.few S.linear)
  let entry (v : L × Fin d) : MakeSwitch.ball K x (2*j+2) × Fin d :=
    (⟨v.1, h.locality hi.le v.1.property⟩, v.2)
  let f (v) := S.pivots.child (entry v)
  have inj : Function.Injective f := by
    rintro ⟨a, k⟩ ⟨b, l⟩ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (S.pivots.child.injective he)
    exact Prod.ext (Subtype.ext (congrArg (fun u : MakeSwitch.ball K x (2*j+2) ↦ u.val) h₁)) h₂
  let Y := Set.range f
  have large : Y.ncard = d * L.ncard := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_fin, mul_comm]
    rfl
  have advance' (a) (ha : a ∈ Y \ Z) :
      ∃ b, B.Adj a b ∧ S.witness (i+1) (R ∪ L) b := by
    obtain ⟨⟨⟨z, k⟩, rfl⟩, hn⟩ := ha
    exact S.advance (traces z) (track z) z.property
      (fun hr ↦ Set.disjoint_left.mp h.disjoint hr z.property)
      (entry (z, k)) rfl (fun hm ↦ hn (.inl hm))
      (fun hm ↦ hn (.inr ⟨z, hm⟩))
  obtain ⟨U, pos, dis, small, hc, hw⟩ :=
    count_next S.linear S.many h.small h.nonempty large bound _ advance'
  refine ⟨U, pos, dis, small, ?_, hw⟩
  calc
    d^(i+1) = d^i * d := pow_succ _ _
    _ ≤ 4^i * L.ncard * d := Nat.mul_le_mul_right d h.large
    _ = 4^i * (d * L.ncard) := by ac_rfl
    _ ≤ 4^i * (4 * U.ncard) := Nat.mul_le_mul_left _ hc
    _ = 4^(i+1) * U.ncard := by rw [pow_succ, mul_assoc]

theorem layers (S : Search G B K x A j d) (hx : x ∈ A) (hi : i ≤ j) :
    ∃ R L, S.Layer i R L := by
  induction i with
  | zero =>
    obtain ⟨y, he⟩ := S.positive _ hx
    have e : B.Adj x y := he
    refine ⟨∅, {y}, Set.singleton_nonempty _, by simp, by simp, by simp, ?_⟩
    rintro z rfl
    have start := Two.start (S.sub.trans S.host) S.acyclic e
    refine ⟨_, _, Trace.start e start, ?_⟩
    rintro a (rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | succ i ih =>
    obtain ⟨R, L, h⟩ := ih (by omega)
    obtain ⟨U, hu⟩ := h.step hi
    exact ⟨R ∪ L, U, hu⟩

theorem positions (S : Search G B K x A j d) (hx : x ∈ A) :
    ∃ P : Set V, d^j ≤ 4^j * P.ncard ∧ P ⊆ MakeSwitch.ball K x (2*j+2) ∧
      ∀ z ∈ P, ∃ H T, Trace G B K x j z H T := by
  obtain ⟨R, P, h⟩ := S.layers hx le_rfl
  refine ⟨P, h.large, h.locality le_rfl, ?_⟩
  intro z hz
  obtain ⟨H, T, ht, _⟩ := h.seq z hz
  exact ⟨H, T, ht⟩

end Chvatal.Strands.Search
