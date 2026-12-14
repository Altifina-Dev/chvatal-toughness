import Chvatal.Covers.State
import Chvatal.Rotations.Assignment

/-!
# Realizing the assignment system by changes to a best cover

A move records only its source name, destination and a set containing
every changed incidence. Each move must be possible by itself. After
performing one move, each remaining move can be realized by pasting
the two original changes.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands Rotations
open scoped Classical

variable {V N : Type*} [Fintype V] [Fintype N] {T : Setup V} {s : State T N}
    {B : ℕ}

structure Move (N V : Type*) where
  src : N
  dst : V
  area : Set V

namespace Move

def works (s : State T N) (B : ℕ) (m : Move N V) :=
  s.pos m.src ∈ m.area ∧ m.dst ∈ m.area ∧ m.area.ncard ≤ B ∧
  ∃ H, Legal T H ∧ Edit s.graph H m.area ∧ Shift s.graph H (s.pos m.src) m.dst

structure Usable (s : State T N) (B : ℕ) (L : Finset (Move N V)) : Prop where
  each : ∀ m ∈ L, works s B m
  separate : ∀ m ∈ L, ∀ n ∈ L, m ≠ n → m.src ≠ n.src ∧ Apart s.graph T.radius m.area n.area

variable {L K : Finset (Move N V)} {m n : Move N V}

lemma Usable.mono (h : Usable s B L) (hs : K ⊆ L) : Usable s B K :=
  ⟨fun m hm ↦ h.each m (hs hm),fun m hm n hn ↦ h.separate m (hs hm) n (hs hn)⟩

lemma Usable.add (h : Usable s B L) (hw : works s B m)
    (ha : ∀ n ∈ L, m.src ≠ n.src ∧ Apart s.graph T.radius m.area n.area) :
    Usable s B (insert m L) := by
  constructor
  · intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · exact hw
    · exact h.each _ hn
  · intro n hn l hl hne
    rcases mem_insert.mp hn with rfl|hn' <;> rcases mem_insert.mp hl with rfl|hl'
    · exact (hne rfl).elim
    · exact ha _ hl'
    · exact ⟨(ha _ hn').1.symm,(ha _ hn').2.symm⟩
    · exact h.separate n hn' l hl' hne

lemma Usable.play (h : Usable s B (insert m L)) (hm : m ∉ L) :
    ∃ t : State T N, Usable t B L ∧ t.pos m.src = m.dst ∧
      ∀ i, i ≠ m.src → t.pos i = s.pos i := by
  obtain ⟨_,_,_,H,hh,he,hs⟩ := h.each m (mem_insert_self _ _)
  let t := s.move m.src m.dst hh hs
  have ht (i) (hi : i ≠ m.src) : t.pos i = s.pos i := Function.update_of_ne hi _ _
  have hp (n) (hn : n ∈ L) : m.src ≠ n.src ∧ Apart s.graph T.radius m.area n.area :=
    h.separate _ (mem_insert_self _ _) _ (mem_insert_of_mem hn)
      (fun he ↦ hm (he.symm ▸ hn))
  refine ⟨t,⟨?_,?_⟩,by simp [t,State.move],ht⟩
  · intro n hn
    obtain ⟨ha,hb,hc,K,hk,he',hs'⟩ := h.each n (mem_insert_of_mem hn)
    obtain ⟨D,hd,hD⟩ := hh.pair hk he he' (hp n hn).2
    unfold works
    rw [ht _ (hp n hn).1.symm]
    refine ⟨ha,hb,hc,D,hd,hD.left,?_⟩
    intro v
    change deg D v + hit v n.dst = deg H v + hit v (s.pos n.src)
    have := hD.sum v
    have := hs' v
    omega
  · intro n hn l hl hne
    obtain ⟨h₁,h₂⟩ := h.separate _ (mem_insert_of_mem hn) _ (mem_insert_of_mem hl) hne
    exact ⟨h₁,h₂.after (hp _ hn).2.symm he⟩

end Move

def system (T : Setup V) (N : Type*) [Fintype N] (B : ℕ) :
    System (State T N) N V (Move N V) where
  pos := State.pos
  src := Move.src
  dst := Move.dst
  usable s L := Move.Usable s B L
  nil _ := ⟨by simp,by simp⟩
  mono hs h := h.mono hs
  play hm h := h.play hm

end Chvatal.Covers
