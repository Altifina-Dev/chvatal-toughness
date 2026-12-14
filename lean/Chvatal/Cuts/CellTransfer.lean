import Chvatal.Cuts.CellPool
import Chvatal.Cuts.Target

/-! # The cell assertion with explicit parameter inequalities -/

namespace Chvatal.Cuts

open Finset Join.Sample
open scoped Classical

variable {V X : Type*} [Finite V] [Finite X] [DecidableEq V]
    {cell : V → X} {G : SimpleGraph V} {T : SimpleGraph X}
    {B b f q Δ P J k : ℕ} {D h ζ c θ : ℝ}

structure Ready (B Δ P J b : ℕ) (D h ζ c θ : ℝ) : Prop where
  target : Target B Δ P J h D
  limits : Limits b B P D ζ
  order : 2*B ≤ b
  expansion : 100*h*(2*B)*(1+2*B*|c|) ≤ b
  seeds : (10:ℝ)^10 ≤ (b:ℝ)^6
  stages : (10:ℝ)^10*2*(spread P B b:ℝ)^2*J ≤ (b:ℝ)^6
  pos : 0 < θ
  one : θ ≤ 1
  trials : 2/θ * 12 ≤ b

theorem cell_transfer (z : Ready B Δ P J b D h ζ c θ)
    (ht : T.Connected) (hdeg : ∀ x, (T.neighborSet x).ncard ≤ Δ)
    (s : Sizes cell b B) (hg : Power G (1/4) c)
    (hi : LocalIndependence G f (b^20)) (hf : 0 < f)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hq : (1+100*h)*(2*f) ≤ q) (hk : k ≤ D*b) :
    ∃ W : Tests V, Bundle k (2*ζ) W ∧ (∀ M ∈ W, ∀ e ∈ M, G.Adj e.1 e.2) ∧
      ∀ (A : Finset V) (H : SimpleGraph X), T ≤ H → Represents G H cell A →
        (∀ M ∈ W, θ * M.card ≤ ((retain M A).card:ℝ)) → Power H 0 (1/4) := by
  have hs (n : ℕ) : CellSupply G cell (2^n) P (rate h (7/8) (2^n)) :=
    cell_supply s hg hi hf hex hq z.order z.target.height z.expansion
      z.target.capacity (by positivity)
  obtain ⟨W,hw,he,hp⟩ := cell_pool ht s hs z.target.height z.limits hk z.target.merge
    z.seeds z.stages z.pos z.one z.trials
  refine ⟨W,hw,he,?_⟩
  intro A H hle hpr htest
  have hh := z.target.height
  have hd := z.target.cutoff
  have ht' := transfer (d := 0) (e := 15/16) ht hle hdeg z.target.merge
    (by norm_num) (by norm_num) (by norm_num)
    (by positivity : 0 ≤ 16*P*D/h) (by positivity : 0 ≤ 8*B/h) (hp A H hle hpr htest)
  rw [show (15/16+(0-1):ℝ) = -(1/16) by norm_num] at ht'
  exact ht'.enlarge z.target.enough

end Chvatal.Cuts
