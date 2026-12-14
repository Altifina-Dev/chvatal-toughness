import Chvatal.Covers.Radius

/-! # Distance from a local change -/

namespace Chvatal.Covers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G H K : SimpleGraph V} {X Y : Set V} {a : ℕ} {x y : V}

def Edit (G H : SimpleGraph V) (X : Set V) :=
  ∀ v ∉ X, G.neighborSet v = H.neighborSet v

def Apart (G : SimpleGraph V) (a : ℕ) (X Y : Set V) :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ Near G a x y

lemma Edit.refl (G : SimpleGraph V) (X : Set V) : Edit G G X := fun _ _ ↦ rfl

lemma Edit.symm (h : Edit G H X) : Edit H G X := fun x hx ↦ (h x hx).symm

lemma Edit.trans (h : Edit G H X) (h' : Edit H K Y) : Edit G K (X ∪ Y) :=
  fun x hx ↦ (h x (fun he ↦ hx (.inl he))).trans (h' x (fun he ↦ hx (.inr he)))

lemma Edit.mono (h : Edit G H X) (hs : X ⊆ Y) : Edit G H Y :=
  fun x hx ↦ h x (fun hi ↦ hx (hs hi))

lemma Edit.adj (h : Edit G H X) (hx : x ∉ X) : G.Adj x y ↔ H.Adj x y :=
  show y ∈ G.neighborSet x ↔ y ∈ H.neighborSet x by rw [h _ hx]

lemma Apart.symm (h : Apart G a X Y) : Apart G a Y X :=
  fun _ hy _ hx hn ↦ h _ hx _ hy hn.symm

lemma Apart.disjoint (h : Apart G a X Y) : Disjoint X Y :=
  Set.disjoint_left.mpr fun x hx hy ↦ h x hx x hy (.refl _ _ _)

lemma Apart.mono {b : ℕ} {S T : Set V} (h : Apart G a X Y)
    (hb : b ≤ a) (hs : S ⊆ X) (ht : T ⊆ Y) : Apart G b S T :=
  fun _ hx _ hy hn ↦ h _ (hs hx) _ (ht hy) (hn.mono hb)

lemma Edit.walk (h : Edit G H X) (p : H.Walk x y)
    (hf : ∀ z ∈ X, ¬ Near G p.length x z) : Near G p.length x y := by
  induction p with
  | nil => exact .refl _ _ _
  | cons e p ih =>
    rw [Walk.length_cons] at hf ⊢
    have ha := near_adj ((h.adj (fun hm ↦ hf _ hm (.refl _ _ _))).mpr e)
    have hh := ih (fun z hz hn ↦ hf z hz ((ha.trans hn).mono (by omega)))
    exact (ha.trans hh).mono (by omega)

lemma Edit.pull (h : Edit G H X) (hf : ∀ z ∈ X, ¬ Near G a x z)
    (hn : Near H a x y) : Near G a x y := by
  obtain ⟨p,hp⟩ := hn.1.exists_walk_length_eq_dist
  have hh := hp.trans_le hn.2
  exact (h.walk p (fun z hz he ↦ hf z hz (he.mono hh))).mono hh

lemma Apart.after {Z : Set V} (h : Apart G a X Y)
    (hz : Apart G a X Z) (he : Edit G H Z) : Apart H a X Y :=
  fun x hx y hy hn ↦ h x hx y hy (he.pull (hz x hx) hn)

end Chvatal.Covers
