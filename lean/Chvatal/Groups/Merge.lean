import Chvatal.Groups.Pruning

/-! # Merging groups until no qualifying star remains -/

namespace Chvatal.Groups

open Finset

/-- The ceiling in the group rule, expressed without division. -/
structure Rule (J a b m : ℕ) : Prop where
  smaller : b ≤ a
  positive : 0 < b
  many : 0 < m
  lower : (m - 1) * J * b ^ 3 < a
  upper : a ≤ m * J * b ^ 3

theorem rule_exists {J a b n : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hn : a ≤ n * J * b ^ 3) : ∃ m ≤ n, Rule J a b m := by
  let P (k : ℕ) := a ≤ k * J * b ^ 3
  have hp : ∃ k, P k := ⟨n,hn⟩
  let m := Nat.find hp
  have hh : a ≤ m * J * b ^ 3 := Nat.find_spec hp
  have hm : 0 < m := Nat.pos_of_ne_zero fun he ↦ by
    rw [he, zero_mul, zero_mul] at hh
    omega
  refine ⟨m, Nat.find_min' hp hn, hba, hb, hm, ?_, hh⟩
  by_contra! h
  have : m ≤ m - 1 := Nat.find_min' hp h
  omega

variable {I : Type*} [DecidableEq I] {w : I → ℕ} {R : I → I → Prop} {J : ℕ}

/-- An admissible collection after merging. Any conditions on the vertex
sets, including their union, can be stored in the predicate P. -/
def Closed (P : Finset I → Prop) (w : I → ℕ) (R : I → I → Prop) (J : ℕ) : Prop :=
  ∀ S, P S → ∀ i ∈ S, ∀ b : ℕ, ∀ M : Finset I, M ⊆ S →
    (∀ j ∈ M, R i j ∧ w j = b) → Rule J (w i) b M.card →
    ∃ z, z ∉ S \ insert i M ∧ w z = w i + M.card * b ∧ P (insert z (S \ insert i M))

theorem finish {P : Finset I → Prop} (hc : Closed P w R J)
    (hr : ∀ i, ¬ R i i) {S : Finset I} (hS : P S) :
    ∃ T : Finset I, P T ∧ ∑ i ∈ T, w i = ∑ i ∈ S, w i ∧ Stopped T w R J := by
  classical
  have hex : ∃ n, ∃ T : Finset I, P T ∧ ∑ i ∈ T, w i = ∑ i ∈ S, w i ∧ T.card = n :=
    ⟨_, S, hS, rfl, rfl⟩
  obtain ⟨T,ht,he,hn⟩ := Nat.find_spec hex
  refine ⟨T,ht,he,?_⟩
  by_contra hs
  unfold Stopped at hs
  push Not at hs
  obtain ⟨i,hi,b,hb,hbi,hcount⟩ := hs
  obtain ⟨m,hm,rule⟩ := rule_exists hb hbi hcount
  obtain ⟨M,hM,hm'⟩ := exists_subset_card_eq hm
  have hsub : M ⊆ T := hM.trans (filter_subset _ _)
  have hprop (j : I) (hj : j ∈ M) : R i j ∧ w j = b := (mem_filter.mp (hM hj)).2
  have hnot : i ∉ M := fun e ↦ hr _ (hprop i e).1
  obtain ⟨z,hz,hw,hP⟩ := hc T ht i hi b M hsub hprop (hm'.symm ▸ rule)
  have hin : insert i M ⊆ T := insert_subset hi hsub
  have heq : ∑ j ∈ insert z (T \ insert i M), w j = ∑ j ∈ S, w j := by
    have hu : ∑ j ∈ M, w j = M.card * b := by
      rw [sum_congr rfl (g := fun _ ↦ b) (fun j hj ↦ (hprop j hj).2), sum_const, smul_eq_mul]
    rw [sum_insert hz, hw, ← hu, ← sum_insert hnot, add_comm, sum_sdiff hin, he]
  have hmin := Nat.find_min' hex ⟨_, hP, heq, rfl⟩
  rw [card_insert_of_notMem hz, card_sdiff_of_subset hin, card_insert_of_notMem hnot] at hmin
  have hb' := card_le_card hin
  rw [card_insert_of_notMem hnot] at hb'
  have := rule.many
  omega

/-- The second assertion of Lemma 3.1. The conclusion retains the full
final collection T as well as the surviving groups U. -/
theorem merge_prune {P : Finset I → Prop} (hc : Closed P w R J)
    (hr : ∀ i, ¬ R i i) (hs : ∀ i j, R i j → R j i)
    (hp : ∀ T, P T → ∀ i ∈ T, 0 < w i) {S : Finset I} (hS : P S) :
    ∃ T U : Finset I, P T ∧ ∑ i ∈ T, w i = ∑ i ∈ S, w i ∧ U ⊆ T ∧
      (∀ i ∈ U, ∀ j ∈ U, ¬ R i j) ∧
      J * ∑ i ∈ S, w i ≤ J * ∑ i ∈ U, w i + 2 * ∑ i ∈ S, w i := by
  obtain ⟨T,ht,he,hf⟩ := finish hc hr hS
  obtain ⟨U,hu,hsep,hb⟩ := prune R hs (hp T ht) hf
  rw [he] at hb
  exact ⟨T,U,ht,he,hu,hsep,hb⟩

end Chvatal.Groups
