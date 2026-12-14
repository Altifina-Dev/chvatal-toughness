import Chvatal.Access.Prepared

/-!
# Extending a path at its two roots

Both accesses have positive length. The extended path meets each of
the corresponding switches exactly at its distinguished terminal.
-/

namespace Chvatal.Access.Prepared

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V} {x : V}
    {M : Prepared G r E} {L : Set (SwitchPath G)} {p q : SwitchPath G} {i j : I}

structure Extension (M : Prepared G r E) (p q : SwitchPath G) : Prop where
  long : 2 ≤ q.walk.length
  ends : ∀ x, x ∈ q.ends ↔ ∃ i, r i ∈ p.ends ∧ x = (M.item i).switch.a
  vertices : ∀ x, x ∈ q.vertices ↔ x ∈ p.vertices ∨
    ∃ i, r i ∈ p.ends ∧ x ∈ (M.item i).access.support

namespace Completion

variable (h : M.Completion L)
include h

lemma at_root (hp : p ∈ L) (hx : x ∈ p.vertices) (hi : x ∈ (M.item i).vertices) :
    x = r i ∧ r i ∈ p.ends := by
  have he : x ∈ p.ends := by
    by_contra hn
    exact ((h.fill x).mp ⟨p, hp, hx, hn⟩).1 ⟨i, hi⟩
  have hm : x ∈ pairedEnds L := ⟨p, hp, he⟩
  rw [h.pairs.ends] at hm
  obtain ⟨j, rfl⟩ := hm
  obtain rfl := M.unique (M.item j).start_mem hi
  exact ⟨rfl, he⟩

lemma endpoints (hp : p ∈ L) :
    ∃ i j, p.src = r i ∧ p.dst = r j ∧ i ≠ j := by
  have hs : p.src ∈ pairedEnds L := ⟨p, hp, .inl rfl⟩
  have hd : p.dst ∈ pairedEnds L := ⟨p, hp, .inr rfl⟩
  rw [h.pairs.ends] at hs hd
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := hd
  exact ⟨i, j, hi.symm, hj.symm, fun eq ↦ p.ne (hi.symm.trans ((congrArg r eq).trans hj))⟩

theorem extend (hp : p ∈ L) : ∃ q, M.Extension p q := by
  obtain ⟨i, j, hi, hj, hn⟩ := h.endpoints hp
  let w := p.walk.copy hi hj
  let l := (M.item i).access.reverse
  let t := (M.item j).access
  have hw : w.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact p.simple.support_nodup
  have left (z) : z ∈ l.support ↔ z ∈ (M.item i).access.support := by simp [l]
  have middle (z) : z ∈ w.support ↔ z ∈ p.vertices := by rw [Walk.support_copy]; rfl
  have hlw := MakeSwitch.append_path (M.item i).simple.reverse hw
    (fun z hz hz' ↦ (h.at_root hp ((middle z).mp hz')
      (.inr ((left z).mp hz) : z ∈ (M.item i).vertices)).1)
  have simple : ((l.append w).append t).IsPath := by
    refine MakeSwitch.append_path hlw (M.item j).simple ?_
    intro z hz hz'
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact (Set.disjoint_left.mp (M.apart hn) (.inr ((left z).mp hz)) (.inr hz')).elim
    · exact (h.at_root hp ((middle z).mp hz) (.inr hz' : z ∈ (M.item j).vertices)).1
  have diff : (M.item i).switch.a ≠ (M.item j).switch.a := by
    intro he
    exact hn (M.unique (M.switch_mem i) (he.symm ▸ M.switch_mem j))
  let q : SwitchPath G := ⟨_, _, _, simple, diff⟩
  have eq (k) : r k ∈ p.ends ↔ k = i ∨ k = j := by
    have inj : Function.Injective r := fun a b he ↦ M.unique (M.item a).start_mem
      ((congrArg (fun z ↦ z ∈ (M.item b).vertices) he).mpr (M.item b).start_mem)
    simp [SwitchPath.ends, hi, hj, inj.eq_iff]
  refine ⟨q, ?_, ?_, ?_⟩
  · have pos (k) : (M.item k).access.length ≠ 0 :=
      fun h₀ ↦ M.access_free k (Walk.eq_of_length_eq_zero h₀)
    change 2 ≤ ((l.append w).append t).length
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
    unfold t
    have := pos i
    have := pos j
    omega
  · intro z
    change z = (M.item i).switch.a ∨ z = (M.item j).switch.a ↔ _
    simp only [eq]
    constructor
    · rintro (he | he)
      · exact ⟨i, .inl rfl, he⟩
      · exact ⟨j, .inr rfl, he⟩
    · rintro ⟨k, rfl | rfl, he⟩
      · exact .inl he
      · exact .inr he
  · intro z
    change z ∈ ((l.append w).append t).support ↔ _
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, left, middle]
    simp only [eq]
    constructor
    · rintro ((hz | hz) | hz)
      · exact .inr ⟨i, .inl rfl, hz⟩
      · exact .inl hz
      · exact .inr ⟨j, .inr rfl, hz⟩
    · rintro (hz | ⟨k, rfl | rfl, hz⟩)
      · exact .inl (.inr hz)
      · exact .inl (.inl hz)
      · exact .inr hz

end Completion

end Chvatal.Access.Prepared
