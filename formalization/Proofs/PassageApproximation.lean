module

public import Proofs.PassageError
public import Proofs.SmoothBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem passageApproximation (n k : ℕ) (M g b x₀ σ : ℝ)
    (hb : 1 < b) (hx : 0 < x₀) (hs : 0 < σ) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    (∀ P : Passage n k, P.bounded M g → P.σ = σ → P.hasConnection C ∧
      ∀ ε, positiveTime ε → AnalyticOnNhd ℝ (P.A ε) univ ∧ cs 0 1 C (-1) b (P.A ε)) ∧
    ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      ∀ x ∈ Icc x₀ b, P.differentiableError l x C c := by
  obtain ⟨K,_,hK⟩ := Whole.control_box n k (max M |σ|)
  obtain ⟨C,hC,hr⟩ := Passage.regular_A n k M g hb hs
  let L := max 1 (max C (2 * Whole.cap n K))
  have hL : 1 ≤ L := le_max_left ..
  obtain ⟨c,hc,he⟩ := Passage.error_uniform n k M g hb hx hs hL
  refine ⟨L,c,zero_lt_one.trans_le hL,hc,?_,he⟩
  intro P hP hσ
  let _ := hP.ne
  exact ⟨Passage.connected (hK P (hP.mem hσ)).1 P.central_real
    ((le_max_right ..).trans (le_max_right ..)),fun ε hε =>
    ⟨P.analytic _,(hr P hP hσ _ hε).mono ((le_max_left ..).trans (le_max_right ..))⟩⟩

end Crossing

