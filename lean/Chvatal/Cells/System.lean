import Chvatal.Cells.Screen

/-!
# Retained cells for any collection of activation lists

The division into cells is chosen before the lists. After seeing all
lists, fix a single set of retained vertices and a 2-tough graph on the
labels. Every listed mark selected by the sample is present in its own
cell. Each ball contains few fixed vertices.
-/

noncomputable section

namespace Chvatal.Cells.Links

open SimpleGraph Finset Filter
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links F R Z d} {B : V → Finset V}

def Division.Accepts (A : L.Division s B) (J : SimpleGraph V) (X : Type*) [Fintype X] (K : ℕ) :
    Prop :=
  ∀ e : X → Fin (s ^ 6) ↪ R, (∀ v, {u | ∃ j, e u j = v}.ncard ≤ K * s ^ 120) →
  ∃ (H : SimpleGraph A.Label) (C : RetainedCells J H) (U : Set R),
    Tough H 2 ∧ Even C.Q.ncard ∧ C.Q ⊆ R ∪ Z ∧
    (∀ i, ((C.Q ∩ ↑(B i)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ)) ∧
    (∀ x ∈ U, x.val ∈ C.mark (A.label x)) ∧ ∀ u, 2 ≤ {j | e u j ∈ U}.ncard

theorem label_system (hd : 1 < d) (hD : (D₀ d : ℝ) + 1 ≤ (d : ℝ) ^ (1.00001 : ℝ)) :
    ∃ Q : ℝ, 4 ≤ Q ∧ ∀ {g : ℕ}, 1 < g → ∀ {c : ℝ}, 0 < c → ∀ K : ℕ,
    ∀ᶠ s : ℕ in atTop, ∀ {V X : Type*} [Fintype V] [Fintype X]
      {F J : SimpleGraph V} {R Z : Set V} [Nonempty R]
      (M : Access V) (L : Links F R Z d) (G : SimpleGraph R) (f q : ℕ),
      Disjoint R Z → F ≤ J → G ≤ J.induce R → 0 < f → Q * f ≤ q →
      (∀ x, ((M.step x).card : ℝ) ≤ (g : ℝ) ^ (1.000001 : ℝ)) →
      (∀ v, (L.incident v).card ≤ D₀ d) →
      (∀ X : Finset R, X.card ≤ s ^ 10 →
        ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card) →
      Power G (1 / 4) c →
      (∀ I : Set R, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard) →
      (∀ Y : Set R, Y.ncard ≤ s ^ 100 → ∀ H : SimpleGraph Y, H ≤ G.induce Y →
        (∀ x, (H.neighborSet x).ncard ≤ f) → 4 * H.edgeSet.ncard ≤ f * Y.ncard) →
      ∃ A : L.Division s (fun x => M.ball x (full g s)), A.Accepts J X K := by
  obtain ⟨Q, hQ, hscreen⟩ := screen hd
  refine ⟨Q, hQ, ?_⟩
  intro g hg c hc K
  obtain ⟨n, hn⟩ := cells hd hD
  obtain ⟨m, hm⟩ := spanning_layer hd hg hc
  obtain ⟨l, hl⟩ := layer_scale hd hc
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m, eventually_ge_atTop l,
    Cuts.eventually_cast ((g : ℝ) ^ (1000 : ℝ)),
    eventually_power (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) < 0.01 by norm_num),
    hscreen c K] with s hsn hsm hsl hsg hsc hs'
  intro V X _ _ F J R Z _ M L G f q hdis hle hG hf hq hdeg hL hsmall hp hex hsp
  obtain ⟨hs, _, _, hcost, _⟩ := hl s hsl
  obtain ⟨_, hvol, _⟩ := M.radii hg hs (ell_large hg hs hsg) hdeg
  have hb := M.incidence hvol
  let B (i : V) := M.ball i (full g s)
  obtain ⟨A⟩ := hn s hsn L B hdis hL hsmall hvol hb
  have hq' : 4 * f ≤ q := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg f)).trans hq
  obtain ⟨T, ht⟩ := hm s hsm M L A G f q hdis hf hq' hdeg hp hex hsp
  refine ⟨A, fun e he => ?_⟩
  obtain ⟨U, hU, hhit, hsum⟩ := hs' A G f q T ht hdis hf hq hp hsp hex
    (fun x => (A.charge_log x).trans hcost) hvol hb e he
  obtain ⟨C, hC, hsub, hball, hmark⟩ := Division.fixed_vertices ht hdis hle hG hs hsc U hsum
  exact ⟨_, C, ↑U, hU, hC, hsub, hball, hmark, hhit⟩

end Chvatal.Cells.Links
