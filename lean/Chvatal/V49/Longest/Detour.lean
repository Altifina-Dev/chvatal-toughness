import Chvatal.V49.Longest.Order

namespace Chvatal.V49.Longest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y a b c d : V} {p : G.Walk x y}

structure MaxPath (p : G.Walk x y) : Prop where
  path : p.IsPath
  longest : ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length

theorem maximal [Fintype V] (h : G.Reachable x y) : ∃ p : G.Walk x y, MaxPath p := by
  classical
  let S := (Finset.range (Fintype.card V)).filter
    (fun n ↦ ∃ p : G.Walk x y, p.IsPath ∧ p.length = n)
  have hw (q : G.Walk x y) (hq : q.IsPath) : q.length ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.length_lt, q,hq,rfl⟩
  obtain ⟨q,hq⟩ := h.exists_isPath
  have hn : S.Nonempty := ⟨q.length, hw q hq⟩
  obtain ⟨p,hp,he⟩ := (Finset.mem_filter.mp (S.max'_mem hn)).2
  exact ⟨p,hp,fun w h ↦ (S.le_max' _ (hw w h)).trans_eq he.symm⟩

def outside (p : G.Walk x y) := {v | v ∉ p.support}

def contacts (p : G.Walk x y) (z : ↥(outside p)) : Set V :=
  {u | u ∈ p.support ∧ ∃ w : ↥(outside p),
    (G.induce (outside p)).Reachable z w ∧ G.Adj u w.val}

variable {z : ↥(outside p)}

lemma detour (ha : a ∈ contacts p z) (hc : c ∈ contacts p z) :
    ∃ (u v : V) (w : G.Walk u v), G.Adj a u ∧ G.Adj v c ∧ w.IsPath ∧
      ∀ i ∈ w.support, i ∉ p.support := by
  obtain ⟨u,hu,ea⟩ := ha.2
  obtain ⟨v,hv,ec⟩ := hc.2
  obtain ⟨w,hw⟩ := (hu.symm.trans hv).exists_isPath
  let f : G.induce (outside p) →g G := ⟨Subtype.val, fun e ↦ e⟩
  refine ⟨u.val,v.val,w.map f,ea,ec.symm,?_,?_⟩
  · rw [Walk.isPath_def, Walk.support_map]
    exact hw.support_nodup.map (show Function.Injective f from Subtype.val_injective)
  · intro i hi
    rw [Walk.support_map] at hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.property

lemma MaxPath.no_extension (h : MaxPath p) {u v : V} (w : G.Walk u v) (hw : w.IsPath)
    (hd : ∀ i ∈ w.support, i ∉ p.support) (q : G.Walk x y)
    (hperm : q.support.Perm (w.support ++ p.support)) : False := by
  have hn : (w.support ++ p.support).Nodup := by
    refine List.nodup_append.mpr ⟨hw.support_nodup,h.path.support_nodup,?_⟩
    rintro i hi _ hj rfl
    exact hd i hi hj
  have hh := h.longest q (Walk.IsPath.mk' (hperm.nodup_iff.mpr hn))
  have hl := hperm.length_eq
  simp only [Walk.length_support,List.length_append] at hl
  omega

/-- Two consecutive vertices cannot both touch the same outside component. -/
lemma MaxPath.next_free (h : MaxPath p) (e : Step a b p) (ha : a ∈ contacts p z) :
    b ∉ contacts p z := by
  intro hb
  obtain ⟨u,v,w,eu,ev,hw,hd⟩ := detour ha hb
  obtain ⟨l,r,he⟩ := pieces e
  apply h.no_extension w hw hd (l.append (.cons eu (w.append (.cons ev r))))
  simp only [Walk.support_append,Walk.support_cons,List.tail_cons,he]
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- A chord between two successors would allow us to reverse the
intervening segment and insert a path through the outside component. -/
lemma MaxPath.no_chord (h : MaxPath p) (e : Ordered p a b c d)
    (ha : a ∈ contacts p z) (hc : c ∈ contacts p z) : ¬ G.Adj b d := by
  intro hbd
  obtain ⟨u,v,w,eu,ev,hw,hd⟩ := detour ha hc
  obtain ⟨l,m,r,he⟩ := e
  apply h.no_extension w hw hd
    (l.append (.cons eu (w.append (.cons ev (m.reverse.append (.cons hbd r))))))
  simp only [Walk.support_append,Walk.support_cons,List.tail_cons,Walk.support_reverse,he]
  simp only [← List.append_assoc]
  apply List.Perm.append_right
  exact List.perm_append_comm.append (List.reverse_perm m.support)

lemma MaxPath.separate (h : MaxPath p) (ea : Step a b p) (ec : Step c d p) (hne : a ≠ c)
    (ha : a ∈ contacts p z) (hc : c ∈ contacts p z) : ¬ G.Adj b d := by
  rcases order ea ec hne with e|e
  · exact h.no_chord e ha hc
  · exact fun he ↦ h.no_chord e hc ha he.symm

end Chvatal.V49.Longest
