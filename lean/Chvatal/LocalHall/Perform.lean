import Chvatal.LocalHall.Plan
import Chvatal.LocalHall.Rotate

/-!
# Realizing the separated sequences in a linear forest

Process one name at a time. Within a sequence the list stores the most
recent step first. Every untouched pivot is still incident with its
original pair of edges, since distinct nodes use distinct pivots.
-/

noncomputable section

namespace Chvatal.LocalHall.Branches

open Cells Finset SimpleGraph
open scoped Classical

variable {V N : Type*} {F H J P : SimpleGraph V} {B C Y : Set V} {β : ℝ} {f p R : ℕ}
    {T : Triples F B C β f} {K : Access V} {x : N → V} (A : Branches T K Y x p R)

def ready (H : SimpleGraph V) (n : N) (k : ℕ) :=
  ∀ (l : Word p) (hl : l.length < R), k ≤ l.length → ∀ j,
    T.Fresh H (A.pivot (A.atNode n l hl.le j))

theorem distinct {n m : N} {l k : Word p} (hl : l.length < R) (hk : k.length < R)
    (j i : Fin p) (h : n ≠ m ∨ l.length ≠ k.length) :
    A.pivot (A.atNode n l hl.le j) ≠ A.pivot (A.atNode m k hk.le i) := by
  intro he
  let a : Node N p R := ⟨(n,l), hl⟩
  let b : Node N p R := ⟨(m,k), hk⟩
  have hh : (a,j) = (b,i) := A.pivots.injective he
  have heq : (n,l) = (m,k) := congrArg Subtype.val (Prod.mk.inj hh).1
  exact h.elim (fun h => h (Prod.mk.inj heq).1)
    (fun h => h (congrArg List.length (Prod.mk.inj heq).2))

theorem as_word {l : Word p} {j : Seq p R} (h : l.map Prod.fst = List.ofFn j) :
    ∃ b : Seq 2 R, l = word j b := by
  have hl : l.length = R := by simpa using congrArg List.length h
  obtain ⟨f, rfl⟩ : ∃ f : Fin R → Fin p × Fin 2, l = List.ofFn f := by
    exact ⟨_, (List.ofFn_get l).symm.trans (List.ofFn_congr hl l.get)⟩
  rw [List.map_ofFn] at h
  obtain rfl := List.ofFn_injective h
  exact ⟨fun i => (f i).2, rfl⟩

variable [Finite V] [Fintype N] {d : V → ℕ} {z : N → V}

theorem run_one (hle : F ≤ J) (hpre : ∀ c : T.centers, P.neighborSet c.val = ∅)
    (hc : Cover J P d z H) (n : N) (hz : z n = x n) (hr : A.ready H n 0)
    (s : List (Fin p)) (hs : s.length ≤ R) :
    ∃ (l : Word p) (H' : SimpleGraph V) (z' : N → V),
      l.map Prod.fst = s ∧ Cover J P d z' H' ∧ z' n = A.place n l ∧
      (∀ m, m ≠ n → z' m = z m) ∧ A.ready H' n s.length ∧
      ∀ m, m ≠ n → A.ready H m 0 → A.ready H' m 0 := by
  induction s with
  | nil => exact ⟨[], H, z, rfl, hc, hz, fun _ _ => rfl, hr, fun _ _ h => h⟩
  | cons j s ih =>
    rw [List.length_cons] at hs
    obtain ⟨l, G, w, hl, hg, hw, hw', hnext, hrest⟩ := ih (by omega)
    have hlen : l.length = s.length := by simpa using congrArg List.length hl
    have hlt : l.length < R := by omega
    let i := A.atNode n l hlt.le j
    let c := A.pivot i
    have hnew : J.Adj c.val (w n) := by
      rw [hw]
      exact hle (A.adj i).symm
    have hout : w n ∉ T.centers := hw ▸ (A.location n l hlt.le).2.1
    obtain ⟨b, H', hc', hkeep⟩ := hg.rotate T n c (hnext l hlt hlen.ge j)
      hnew hout (hpre c)
    refine ⟨(j,b) :: l, H', _, by simp [hl], hc', ?_, ?_, ?_, ?_⟩
    · rw [Function.update_self, A.child n l hlt.le]
    · intro m hm
      rw [Function.update_of_ne hm, hw' _ hm]
    · intro k hk hk' a
      rw [List.length_cons] at hk'
      exact hkeep _ (A.distinct hk hlt a j (Or.inr (by omega))) (hnext k hk (by omega) a)
    · intro m hm h k hk hk' a
      exact hkeep _ (A.distinct hk hlt a j (Or.inl hm)) (hrest m hm h k hk hk' a)

theorem run (hle : F ≤ J) (hpre : ∀ c : T.centers, P.neighborSet c.val = ∅)
    (hc : Cover J P d x H) (hr : ∀ c, T.Fresh H c)
    (j : N → Seq p R) :
    ∃ (H' : SimpleGraph V) (b : N → Seq 2 R),
      Cover J P d (fun n => A.place n (word (j n) (b n))) H' := by
  have process (U : Finset N) :
      ∃ (G : SimpleGraph V) (z : N → V), Cover J P d z G ∧
        (∀ n ∈ U, ∃ b, z n = A.place n (word (j n) b)) ∧
        ∀ n ∉ U, z n = x n ∧ A.ready G n 0 := by
    induction U using Finset.induction_on with
    | empty => exact ⟨H, x, hc, by simp, fun _ _ => ⟨rfl, fun _ _ _ _ => hr _⟩⟩
    | @insert n U hn ih =>
      obtain ⟨G, z, hg, hw, hrest⟩ := ih
      obtain ⟨hz, hready⟩ := hrest n hn
      obtain ⟨l, G', z', hl, hg', hn', hz', _, hkeep⟩ :=
        A.run_one hle hpre hg n hz hready (List.ofFn (j n)) (by simp)
      obtain ⟨b, rfl⟩ := as_word hl
      refine ⟨G', z', hg', ?_, ?_⟩
      · intro m hm
        rcases mem_insert.mp hm with rfl | hm
        · exact ⟨b, hn'⟩
        have hne : m ≠ n := fun h => hn (h ▸ hm)
        rw [hz' m hne]
        exact hw _ hm
      · intro m hm
        obtain ⟨hne, hm'⟩ := not_or.mp (mt mem_insert.mpr hm)
        exact ⟨(hz' m hne).trans (hrest m hm').1, hkeep m hne (hrest m hm').2⟩
  obtain ⟨G, z, hg, hw, _⟩ := process univ
  choose b hb using fun n => hw n (mem_univ _)
  exact ⟨G, b, (funext hb : z = _) ▸ hg⟩

end Chvatal.LocalHall.Branches
