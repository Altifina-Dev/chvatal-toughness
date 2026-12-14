import Chvatal.Covers.Bands
import Chvatal.Covers.Edit

/-!
# Neighborhoods of visited positions

An earlier pivot lies within one step of the position obtained by
cutting there. Thus the closed neighborhood of the visited positions
contains both ends of each changed edge.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {a b : ℕ} {x y : V}

def zone (G : SimpleGraph V) (a : ℕ) (X : Set V) :=
  {z | ∃ x ∈ X, Near G a z x}

lemma zone_self (G : SimpleGraph V) (a : ℕ) (X : Set V) : X ⊆ zone G a X :=
  fun x hx ↦ ⟨x,hx,.refl _ _ _⟩

lemma zone_mono (G : SimpleGraph V) (a : ℕ) (h : X ⊆ Y) :
    zone G a X ⊆ zone G a Y := by
  rintro z ⟨u,hu,hn⟩
  exact ⟨u,h hu,hn⟩

lemma zone_ball [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : ℕ) (X : Set V) :
    zone G a X = ↑(X.toFinset.biUnion fun v ↦ ball G v a) := by
  ext x
  simp only [zone,Set.mem_ofPred_eq,mem_coe,mem_biUnion,Set.mem_toFinset,mem_ball]
  exact ⟨fun ⟨v,hv,hn⟩ ↦ ⟨v,hv,hn.symm⟩,fun ⟨v,hv,hn⟩ ↦ ⟨v,hv,hn.symm⟩⟩

lemma zone_bound [Fintype V] [DecidableEq V] (h : Linear G) (a : ℕ) (X : Set V) :
    (zone G a X).ncard ≤ X.ncard*((a+1)*2) := by
  rw [zone_ball,Set.ncard_coe_finset]
  apply card_biUnion_le.trans
  have he : X.toFinset.card = X.ncard := by rw [← Set.ncard_coe_finset,Set.coe_toFinset]
  simpa only [sum_const,smul_eq_mul,he] using
    sum_le_sum (s := X.toFinset) (fun v _ ↦ ball_bound h v a)

lemma Apart.expand (h : Apart G (a+2) X Y) : Apart G a (zone G 1 X) (zone G 1 Y) := by
  rintro v ⟨x,hx,hv⟩ w ⟨y,hy,hw⟩ hn
  exact h x hx y hy (((hv.symm.trans hn).trans hw).mono (by omega))

end Chvatal.Covers
