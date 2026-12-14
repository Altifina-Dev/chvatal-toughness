import Chvatal.Toughness

/-!
# Cutting a walk at two marked steps

When the starting vertices of the steps differ, one comes first.
In that order the walk splits into a prefix, a middle piece and a
suffix. We record their vertex lists, including both endpoints of each
piece. A later reversal can then be checked by permuting these lists.
-/

namespace Chvatal.V49.Longest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y a b c d : V} {p : G.Walk x y}

def Step (a b : V) : {x y : V} → G.Walk x y → Prop
  | _, _, .nil => False
  | u, _, @Walk.cons _ _ _ v _ _ q => (a = u ∧ b = v) ∨ Step a b q

lemma successor (ha : a ∈ p.support) (hne : a ≠ y) : ∃ b, Step a b p := by
  induction p with
  | nil => simp [hne] at ha
  | @cons u v w e q ih =>
    rcases List.mem_cons.mp ha with h|h
    · exact ⟨v,.inl ⟨h,rfl⟩⟩
    obtain ⟨b,hb⟩ := ih h hne
    exact ⟨b,.inr hb⟩

lemma pieces (h : Step a b p) :
    ∃ (l : G.Walk x a) (r : G.Walk b y), p.support = l.support ++ r.support := by
  induction p with
  | nil => exact False.elim h
  | @cons u v w e q ih =>
    rcases h with ⟨rfl,rfl⟩|h
    · exact ⟨.nil,q,rfl⟩
    obtain ⟨l,r,he⟩ := ih h
    exact ⟨.cons e l,r,by simp [he]⟩

lemma in_support (h : Step a b p) : a ∈ p.support ∧ b ∈ p.support := by
  obtain ⟨l,r,e⟩ := pieces h
  simp [e]

def Ordered (p : G.Walk x y) (a b c d : V) : Prop :=
  ∃ (l : G.Walk x a) (m : G.Walk b c) (r : G.Walk d y),
    p.support = l.support ++ m.support ++ r.support

lemma order (h : Step a b p) (h' : Step c d p) (hne : a ≠ c) :
    Ordered p a b c d ∨ Ordered p c d a b := by
  induction p with
  | nil => exact False.elim h
  | @cons u v w e q ih =>
    rcases h with ⟨rfl,rfl⟩|h <;> rcases h' with ⟨h₁,h₂⟩|h'
    · exact (hne h₁.symm).elim
    · obtain ⟨m,r,hm⟩ := pieces h'
      exact .inl ⟨.nil,m,r,by simp [hm]⟩
    · subst c d
      obtain ⟨m,r,hm⟩ := pieces h
      exact .inr ⟨.nil,m,r,by simp [hm]⟩
    rcases ih h h' with ⟨l,m,r,he⟩|⟨l,m,r,he⟩
    · exact .inl ⟨.cons e l,m,r,by simp [he]⟩
    · exact .inr ⟨.cons e l,m,r,by simp [he]⟩

lemma Ordered.different (h : Ordered p a b c d) (hp : p.IsPath) : b ≠ d := by
  obtain ⟨l,m,r,he⟩ := h
  have hn := hp.support_nodup
  rw [he,List.nodup_append] at hn
  rintro rfl
  exact hn.2.2 b (List.mem_append_right _ m.start_mem_support) b r.start_mem_support rfl

lemma different (hp : p.IsPath) (h : Step a b p) (h' : Step c d p) (hne : a ≠ c) :
    b ≠ d := (order h h' hne).elim (fun e ↦ e.different hp) (fun e ↦ (e.different hp).symm)

end Chvatal.V49.Longest
