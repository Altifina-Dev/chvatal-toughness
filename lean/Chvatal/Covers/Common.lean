import Chvatal.Covers.Witness
import Chvatal.Covers.Far
import Chvatal.Covers.Double
import Chvatal.Covers.Attach

/-!
# An adjacency forces a close pair of visits

If only the last positions are close, the two preceding changes and
the two final cuts form three separated regions. The cuts are directed.
Join the two successors first, then make the two attachments.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] {T : Setup V} {G : SimpleGraph V}
    {D : Direction G} {R U Z B : Set V} {p q r s : V} {i a : ℕ}

omit [Fintype V] in
lemma remote_pair (hn : Near G a p q) (h : Apart G (2*a) U (insert q B)) :
    Apart G a U {p,q} := by
  intro u hu v hv
  rcases hv with rfl|rfl
  · intro he
    exact h u hu q (Set.mem_insert _ _) ((he.trans hn).mono (by omega))
  · exact fun he ↦ h u hu _ (Set.mem_insert _ _) (he.mono (by omega))

theorem meet_close (h : Best T G) (ha : 1 ≤ T.radius)
    (hr : deg G r < T.demand r) (hs : deg G s < T.demand s)
    (h₁ : Previous T D r p U) (h₂ : Previous T D s q B)
    (h₃ : Apart G (T.radius+2) U B)
    (h₄ : Apart G (T.radius+2) U {p,q}) (h₅ : Apart G (T.radius+2) B {p,q})
    (e : T.graph.Adj p q) : False := by
  obtain ⟨H,v,x,hh,hx,hx',hp,ex⟩ := h₁
  obtain ⟨K,w,y,hk,hy,hy',hq,ey⟩ := h₂
  let C := zone G 1 {p,q}
  have hp' : p ∈ C := zone_self _ _ _ (.inl rfl)
  have hq' : q ∈ C := zone_self _ _ _ (.inr rfl)
  have hx'' : x ∈ C := ⟨p,.inl rfl,near_adj (hp ▸ D.edge _ hx)⟩
  have hy'' : y ∈ C := ⟨q,.inr rfl,near_adj (hq ▸ D.edge _ hy)⟩
  obtain ⟨F,hF,hed,hd⟩ := h.double hx hy hp hq hx' hy' hx'' hy'' hp' hq' e
  exact h.attach ha hr hs (zone_self _ _ _ hh.start) (zone_self _ _ _ hk.start)
    (zone_self _ _ _ hh.last) (zone_self _ _ _ hk.last) hx'' hy''
    hh.legal hk.legal hF hh.edit hk.edit hed hh.shift hk.shift hd
    h₃.expand h₄.expand h₅.expand ex ey

theorem Witness.common (h : Best T G) (ha : 1 ≤ T.radius)
    (ht : ∀ r ∈ R, deg G r < T.demand r)
    (hs : ∀ r ∈ R, ∀ s ∈ R, G.Reachable r s → r = s)
    (h₁ : Witness T D R Z i p U) (h₂ : Witness T D R Z i q B)
    (e : T.graph.Adj p q)
    (hu : Apart G (2*(T.radius+2)) U (insert q B))
    (hb : Apart G (2*(T.radius+2)) B (insert p U)) : False := by
  obtain ⟨r,hr,⟨H,hh⟩,hp,hp'⟩ := h₁.data
  obtain ⟨s,hs',⟨K,hk⟩,hq,hq'⟩ := h₂.data
  by_cases hi : i = 0
  · rw [hp hi,hq hi] at e
    exact e.ne (hs r hr s hs' (h.blocked ha (ht _ hr) (ht _ hs') e).1)
  have hi' := Nat.pos_of_ne_zero hi
  by_cases hn : Near G (T.radius+2) p q
  · have h₄ := remote_pair hn hu
    have h₅ := remote_pair hn.symm hb
    have h₃ := hu.mono (show T.radius+2 ≤ 2*(T.radius+2) by omega)
      (Set.Subset.refl U) (Set.subset_insert q B)
    apply meet_close h ha (ht _ hr) (ht _ hs') (hp' hi' (h₄.symm p (.inl rfl)))
      (hq' hi' (h₅.symm q (.inl rfl))) h₃ h₄ _ e
    simpa only [Set.pair_comm q p] using h₅
  have hw : Apart G (T.radius+2) (insert p U) (insert q B) := by
    intro x hx y hy he
    rcases hx with rfl|hx
    · rcases hy with rfl|hy
      · exact hn he
      · exact hb _ hy _ (.inl rfl) (he.symm.mono (by omega))
    · exact hu _ hx _ hy (he.mono (by omega))
  exact h.far ha (ht _ hr) (ht _ hs') (zone_self _ _ _ hh.start)
    (zone_self _ _ _ hk.start) (zone_self _ _ _ hh.last) (zone_self _ _ _ hk.last)
    hh.legal hk.legal hh.edit hk.edit hh.shift hk.shift hw.expand e

end Chvatal.Covers
