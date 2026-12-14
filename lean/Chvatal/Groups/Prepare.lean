import Chvatal.Groups.Lists

/-! # Constructing the full family of neighbor lists -/

namespace Chvatal.Groups

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {T : ℕ}

def constant (T : ℕ) := 10^16 * T^2

structure Prepared (G : SimpleGraph V) (T : ℕ) (F : Family V) (R : Lists V) : Prop where
  mem : ∀ r D, D ∈ F r ↔ Eligible G r D ∧ (r = 1 ∨ ∃ b, Merged F R 100 r b D)
  aux : ∀ r, 0 < r → ∀ D ∈ F r, (R r D).ncard = T*r ∧ R r D ⊆ neighbors G D
  load : ∀ r, 0 < r → ∀ v, #{D ∈ F r | v ∈ R r D} ≤ 100*T*(constant T)^(2*r-1)

variable [Finite V]

omit [Finite V] in
private lemma seed_bound {F : Family V} {R : Lists V} {K : ℝ} (hK : 2 ≤ K)
    (hf : ∀ r D, D ∈ F r ↔ Eligible G r D ∧ (r = 1 ∨ ∃ b, Merged F R 100 r b D))
    (r : ℕ) (v : V) :
    (#{D ∈ through F r v | ¬ ∃ b, Merged F R 100 r b D} : ℝ) ≤ cap K r / 2 := by
  let S := {D ∈ through F r v | ¬ ∃ b, Merged F R 100 r b D}
  by_cases hs : S.Nonempty
  · have hh (D : Set V) (hd : D ∈ S) : r = 1 ∧ D = {v} := by
      obtain ⟨hd,hn⟩ := mem_filter.mp hd
      obtain ⟨hD,hv⟩ := mem_filter.mp hd
      obtain ⟨he,h⟩ := (hf r D).mp hD
      have hr := h.resolve_right hn
      obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp (he.1.trans hr)
      rw [hx] at hv
      exact ⟨hr, hx.trans (congrArg singleton (Set.mem_singleton_iff.mp hv).symm)⟩
    obtain ⟨D,hD⟩ := hs
    have hc : S ⊆ {{v}} := fun E hE ↦ mem_singleton.mpr (hh E hE).2
    have hc' : (S.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card hc).trans (card_singleton _).le
    apply hc'.trans
    rw [(hh D hD).1, cap_eq (by linarith) (by decide)]
    norm_num
    linarith
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    exact div_nonneg (cap_nonneg (by linarith) _) (by norm_num)

theorem prepare (ht : 0 < T) (he : Expansion G T) :
    ∃ (F : Family V) (R : Lists V), Prepared G T F R := by
  let K : ℝ := constant T
  have heq : K = 10^16 * (T : ℝ)^2 := by norm_num [K, constant]
  have hK : 2 ≤ K := by
    have hh : (1 : ℝ) ≤ T := by exact_mod_cast ht
    nlinarith
  have hK' : 0 < K := by linarith
  obtain ⟨pick,hp⟩ := selector ht he K hK'.le
  obtain ⟨F,R,hf,hr⟩ := stages 100 (Eligible G) (fun r _ ↦ r = 1) pick
  have hel (r : ℕ) (D : Set V) (hD : D ∈ F r) : Eligible G r D := ((hf r D).mp hD).1
  have setup : Setup F R K T (100*T) 100 := by
    refine ⟨hK',?_,by positivity,by positivity,by decide,?_,?_,fun r _ ↦ seed_bound hK hf r⟩
    · norm_num
      nlinarith [sq_nonneg (T : ℝ)]
    · intro r _ D hd
      rw [hr r]
      exact (hp _ _ (hel r)).1 D hd
    · intro r _ hb v
      rw [hr r]
      exact ((hp _ _ (hel r)).2 hb).2 v
  refine ⟨F,R,hf,?_,?_⟩
  · intro r h
    rw [hr r]
    exact ((hp _ _ (hel r)).2 (count setup h).groups).1
  · intro r h v
    have hh := (count setup h).uses v
    have hb : (1 : ℝ) ≤ r := by exact_mod_cast h
    have hc : cap K r ≤ K^(2*r-1) := by
      rw [cap_eq hK' h]
      exact div_le_self (by positivity) (one_le_pow₀ hb)
    have hu := hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    unfold K at hu
    exact_mod_cast hu

end Chvatal.Groups
