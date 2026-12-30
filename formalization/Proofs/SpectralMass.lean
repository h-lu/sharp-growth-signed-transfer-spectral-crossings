module

public import Proofs.SpectralProfile
public import Proofs.PassageRegular

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Passage

theorem spectral_mass (n k : ℕ) (M g : ℝ) (hs : 0 < σ) :
    ∃ C > (0:ℝ), ∀ P : Passage n k, P.bounded M g → P.σ = σ →
    ∀ ε > (0:ℝ), ∀ x ≥ (0:ℝ), degrees n fun j =>
      |S (P.A ε) j x (-1) - P.weightSum j x| ≤ C*ε := by
  obtain ⟨H,hH,hh⟩ := spectral_profile (g := g) n k M hs
  have hmass : 0 ≤ ∫ t, Tail.gauss t := integral_nonneg fun t => (Tail.gauss_pos t).le
  refine ⟨H*σ*(1+∫ t, Tail.gauss t),by positivity,?_⟩
  intro P hp hσ ε he x hx j hj
  let d := σ*√ε
  have hd : 0 < d := by unfold d; positivity
  have hx' : (-1:ℝ) ≤ x := by linarith
  have h₁ : Continuous (fun t => sigma j (P.A ε t)) := (continuous_sigma n j).comp (P.cont_A ε)
  have h₂ : Continuous (fun t : ℝ => sigma j (t • cx P.D)) :=
    (continuous_sigma n j).comp (continuous_id.smul continuous_const)
  have h₃ : Continuous (fun t : ℝ => H*√ε*Tail.gauss (t/d)) := by
    unfold Tail.gauss
    fun_prop
  rw [← hp.drift_integral hx hj.2,S,S,← intervalIntegral.integral_sub
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hx').trans
  apply (intervalIntegral.integral_mono_on hx'
    (((h₁.sub h₂).norm).intervalIntegrable _ _) (h₃.intervalIntegrable _ _) ?_).trans
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div _ hd.ne',
      smul_eq_mul,intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hx' hd.le)]
    have hi := setIntegral_le_integral (s := Ioc (-1/d) (x/d)) Tail.gauss_int
      (Eventually.of_forall fun t => (Tail.gauss_pos t).le)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hi.trans (le_add_of_nonneg_left zero_le_one)) hd.le) (by positivity))
    unfold d
    apply le_of_eq
    linear_combination H*σ*(1+∫ t, Tail.gauss t) * sq_sqrt he.le
  intro t _
  rw [Real.norm_eq_abs]
  exact hh P hp hσ ε he t j hj

end Passage
end Crossing
