import Chvatal.Rotations.Distribution
import Chvatal.Rotations.Front

/-! # One offer for each pair of an arc and a witness at its tail -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq W]
  (L : Level V W) (J : Finset E) (f g : E → V) (α : ℝ)

namespace Level

def tickets : Finset (E × W) :=
  J.biUnion fun e ↦ (L.bin (f e)).image (e,·)

omit [DecidableEq V] in
lemma mem_tickets {a : E × W} : a ∈ L.tickets J f ↔ a.1 ∈ J ∧ a.2 ∈ L.bin (f a.1) := by
  rcases a with ⟨e,i⟩
  simp [tickets]

omit [DecidableEq V] in
lemma sum_tickets (w : E × W → ℝ) :
    ∑ a ∈ L.tickets J f, w a = ∑ e ∈ J, ∑ i ∈ L.bin (f e), w (e,i) := by
  unfold tickets
  rw [sum_biUnion]
  · exact sum_congr rfl fun e _ ↦ sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
  · intro e _ k _ hne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    exact hne (Prod.mk.inj he).1.symm

noncomputable def price (a : E × W) := α * L.weight a.2

def record (a : E × W) := insert (f a.1) (L.past a.2)

noncomputable def marked (U : Set V) (a : E × W) :=
  if (L.record f a ∩ U).Nonempty then L.price α a else 0

lemma pivot_sum (a : E × W → ℝ) (x : V → ℝ)
    (h : ∀ e, ∑ i ∈ L.bin (f e), a (e,i) = α * x (f e)) (v : V) :
    ∑ i ∈ L.tickets J f with g i.1 = v, a i = give J f g α x v := by
  rw [sum_filter,L.sum_tickets,give,send,sum_filter,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : g e = v
  · simpa only [he,ite_true] using h e
  · simp [he]

lemma pivot_mass (v : V) :
    ∑ i ∈ L.tickets J f with g i.1 = v, L.price α i = give J f g α L.mass v :=
  L.pivot_sum J f g α _ _ (fun e ↦ by simp [price,mass,mul_sum]) v

lemma pivot_marked (U : Set V) (v : V) :
    ∑ i ∈ L.tickets J f with g i.1 = v, L.marked f α U i =
      give J f g α (L.including U) v := by
  apply L.pivot_sum
  intro e
  simp [including,mul_sum,marked,record,price,mul_ite]
  apply sum_congr rfl
  intro i _
  split <;> rename_i h <;> simp [h]

omit [DecidableEq V] in
lemma total_price :
    ∑ i ∈ L.tickets J f, L.price α i = ∑ e ∈ J, α * L.mass (f e) := by
  rw [L.sum_tickets]
  simp [price,mass,mul_sum]

end Level
end Chvatal.Rotations
