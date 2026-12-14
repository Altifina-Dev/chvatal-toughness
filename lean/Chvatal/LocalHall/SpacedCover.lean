import Chvatal.LocalHall.QuotaSubset
import Chvatal.LocalHall.Restore

/-!
# The spaced cover from the short path lemma

Demand one accounts for the required personal leaves. The short
forest on the remaining vertices is used with the pairs of sides as
additional prescriptions. Restoring the centers gives the consecutive
triples needed for the final rotations.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Cells Finset Rotations Strands
open scoped Classical

universe v

variable {V : Type v} [Fintype V] {A B C : Set V} {J F P : SimpleGraph V} {d : V → ℕ}
    {f t M u : ℕ} {β γ : ℝ}

structure Prescription (P : SimpleGraph V) (d : V → ℕ) (A B C : Set V) : Prop where
  matching : ∀ x, (P.neighborSet x).ncard ≤ 1
  missing : ∀ x ∈ A ∪ B ∪ C, P.neighborSet x = ∅
  degree : ∀ x, 1 ≤ d x ∧ d x ≤ 2
  full : ∀ x ∈ A ∪ B ∪ C, d x = 2
  prescribed : ∀ x, (P.neighborSet x).Nonempty → d x = 2

omit [Fintype V] in
theorem Prescription.outside (hp : Prescription P d A B C) (x y : V) (he : P.Adj x y) :
    x ∉ A ∪ B ∪ C := by
  intro hx
  have hh : y ∈ P.neighborSet x := he
  rw [hp.missing _ hx] at hh
  exact hh

namespace Triples.Network

variable {T : Triples F B C β f} (W : T.Network t M)

include W in
theorem spaced (q : ShortQuota.{v} β γ t f u M)
    (ht : PivotScale t) (ht₁ : 32 ≤ t) (ht₂ : 2 ≤ (t : ℝ) ^ (0.01 : ℝ))
    (hu : 2 ≤ u) (hell : 1000 ≤ ell t u) (hM : u ≤ M)
    (hab : Disjoint A B) (hac : Disjoint A C) (hle : F ≤ J)
    (he : Expands J A t) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hs : ∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card)
    (hp : Prescription P d A B C)
    (rel : C → C → Prop) (hrefl : ∀ v, rel v v) (hsym : ∀ v w, rel v w → rel w v)
    (hrel : ∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.001 : ℝ)) :
    ∃ H, Spaced (J ⊔ P) P d C rel H := by
  have exp : Expands (J ⊔ P ⊔ T.duos) A t := by
    intro I hi
    have hh : J.IsIndepSet I := J.isIndepSet_iff.mpr fun x hx y hy hxy hadj =>
      (J ⊔ P ⊔ T.duos).isIndepSet_iff.mp hi hx hy hxy (.inl (.inl hadj))
    refine (he _ hh).trans (Set.ncard_le_ncard ?_)
    rintro x ⟨hx,y,hy,hyx⟩
    exact ⟨hx,y,hy,.inl (.inl hyx)⟩
  have hm (x) (hx : x ∈ C) := hp.missing _ (Or.inr hx)
  have hfull (x) (hx : (P ⊔ T.duos).neighborSet x |>.Nonempty) : d x = 2 := by
    obtain ⟨y,h | h⟩ := hx
    · exact hp.prescribed _ ⟨_,h⟩
    · exact hp.full _ (Or.inr (T.duo_mem h))
  have hsup (x y) (h : (P ⊔ T.duos).Adj x y) : x ∈ T.centersᶜ := by
    rcases h with h | h
    · exact fun hc => hp.outside _ _ h (Or.inl (Or.inr (T.subset hc)))
    · exact T.out (T.duo_mem h)
  obtain ⟨N,_,x,H,hsub,hpres,hacy,hcount,hiso,hout,hn⟩ :=
    restrict_quota (P := P ⊔ T.duos) (H := J ⊔ P ⊔ T.duos) q (W.tests u)
      (hle.trans (le_sup_left.trans le_sup_left)) (sup_le_sup_right le_sup_right _)
      (T.prescribed_matching hp.matching hm)
      (T.prescribed_missing hac (fun _ hx => hp.missing _ (.inl (.inl hx))))
      hp.degree (fun _ hx => hp.full _ (.inl (.inl hx))) hfull exp hdeg hl hs
      (W.volume ht (by omega) hell) (W.incidence ht (by omega) hell)
      (fun _ ha hc => Set.disjoint_left.mp hab ha (T.subset hc)) hsup
  obtain ⟨G,hG,hpG,haG,hdG,hfG⟩ := T.restore (hle.trans le_sup_left) hm hsub hpres hacy
    (fun c => hiso _ (fun h => h c.property))
  have hc : Cover (J ⊔ P) P d x G := by
    refine ⟨hG,hpG,haG,?_⟩
    intro v
    by_cases hv : v ∈ T.centers
    · let c : T.centers := ⟨v,hv⟩
      have hh : G.neighborSet v = {T.left c,T.right c} := (T.fresh_iff _ _).mp (hfG c)
      rw [hh, Set.ncard_pair (T.lr _ _), hp.full _ (.inl (.inr (T.subset hv))),
        sum_eq_zero (fun n _ => hit_zero (fun h : v = x n => hout n (h ▸ hv))), add_zero]
    · rw [hdG _ hv]
      exact hcount _ hv
  exact W.finish ht ht₁ ht₂ hu hell hM (hle.trans le_sup_left)
    (fun c => hp.missing _ (.inl (.inr (T.subset c.property)))) (fun v => (hp.degree v).1)
    (fun v hv => hp.full _ (.inr hv)) (fun v => (hp.degree v).2)
    hc hfG hn rel hrefl hsym hrel

end Triples.Network

end Chvatal.LocalHall
