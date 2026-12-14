import Chvatal.Strands.Complete.Contacts
import Chvatal.Strands.Complete.Lift

/-!
# Realizing the collector in a module

Lift the activated paths from the cores, join the displaced positions to
the chosen matching and add the specified contact edges. The outstanding
ends now coincide with the contacts.
-/

namespace Chvatal.Strands.Plan

open SimpleGraph Cells Function

variable {V D E : Type*} [Finite D] {G : SimpleGraph V} {J F : SimpleGraph D}
    {A W : Set D} {l t s j n : ℕ} (P : Plan J F A W l t s j n)
    (e : D ↪ V) {Q : Set V} {T : Set E}

lemma lifted (sub : J.map e ≤ G) (pos : E → A) (z : T → e '' P.U)
    (hz : ∀ i : T, z i ∈ (P.positions.lift e).possible (pos i))
    (dis : Pairwise fun i k : T ↦ Disjoint ((P.positions.lift e).touch (pos i) (z i))
      ((P.positions.lift e).touch (pos k) (z k))) :
    ∃ H, Leads G (e '' P.U) (e '' tips P.strands P.U)
      (Set.range (fun i : T ↦ e (pos i).val) ∪ Set.range (fun i ↦ (z i).val)) H := by
  let x (i : T) := pos i
  let y (i : T) := (Positions.imageEquiv e P.U).symm (z i)
  have hy (i) : (y i).val ∈ P.options (x i) := hz i
  let a (i) : P.options (x i) := ⟨(y i).val, hy i⟩
  have sep : Pairwise fun i k ↦ Disjoint (P.used (x i) (a i)) (P.used (x k) (a k)) := by
    intro i k ne
    exact Set.disjoint_left.mpr fun v hi hk ↦ Set.disjoint_left.mp (dis ne)
      ((P.indices_used (x i) (y i) (hy i) v).mpr hi)
      ((P.indices_used (x k) (y k) (hy k) v).mpr hk)
  obtain ⟨_, H, L, hs, hL, _⟩ := P.simultaneous x a sep
  have hh := (hL.leads P.valid hs).map e sub
  have eq : e '' names (fun i ↦ (x i).val) (fun i ↦ (a i).val) =
      Set.range (fun i : T ↦ e (pos i).val) ∪ Set.range (fun i ↦ (z i).val) := by
    ext v
    constructor
    · rintro ⟨u, ⟨i, rfl | rfl⟩, rfl⟩
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨i, (Positions.value e (z i)).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(x i).val, ⟨i, .inl rfl⟩, rfl⟩
      · exact ⟨(a i).val, ⟨i, .inr rfl⟩, Positions.value e (z i)⟩
  rw [eq] at hh
  exact ⟨_, hh⟩

theorem links [Finite V] (c : E ↪ D) (sub : J.map e ≤ G) (factor : F ≤ J)
    (h : (P.positions.lift e).Matched G Q (fun i ↦ P.atContact (c i)) T)
    (sep : Disjoint (e '' P.U) Q)
    (apart : Disjoint ((e '' P.U) ∪ Q) ((e ∘ c) '' T)) :
    ∃ H, Links G ((e '' P.U) ∪ Q) ((e '' tips P.strands P.U) ∪ Q) ((e ∘ c) '' T) H := by
  let pos (i) := P.atContact (c i)
  obtain ⟨z, N, hz, dis, inj, hn, verts, adj⟩ := h
  obtain ⟨H, lead⟩ := P.lifted e sub pos z hz dis
  let x (i : T) := e (pos i).val
  let contact (i : T) := e (c i)
  have dx : Disjoint (Set.range x) (Set.range (fun i ↦ (z i).val)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
    have eq : (k, true) = (i, false) := inj hk
    exact (by decide : true ≠ false) (Prod.mk.inj eq).2
  have ix : Injective x := by
    intro i k he
    have eq : (i, false) = (k, false) := inj he
    exact (Prod.mk.inj eq).1
  have ic : Injective contact :=
    e.injective.comp (c.injective.comp Subtype.val_injective)
  have same : Set.range contact = (e ∘ c) '' T := by
    ext v
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.property, hi⟩, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩⟩
  have edge (i : T) : G.Adj (contact i) (x i) :=
    sub (map_adj_apply.mpr (factor (P.adj (c i)).2))
  have joined := lead.matching sep dx hn verts (by rintro _ ⟨i, rfl⟩; exact adj i)
  rw [← same] at apart ⊢
  exact joined.contacts apart ic ix edge

end Chvatal.Strands.Plan
