module

public import Proofs.JacobiExp
public import Proofs.TotalContinuity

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

theorem profile_ne (ξ : Fin k → ℝ) : profile ξ (‖ξ‖+1) ≠ 0 := by
  apply mul_ne_zero (exp_pos _).ne'
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have h : ξ i ≤ ‖ξ‖ := (le_abs_self _).trans (norm_le_pi_norm ξ i)
  exact pow_ne_zero _ (by linarith)

theorem profile_int (ξ : Fin k → ℝ) : Integrable (profile ξ) := by
  obtain ⟨K,hK,h⟩ := profile_bound k ‖ξ‖
  exact Tail.integrable hK (profile_diff ξ).continuous
    fun t => (h ξ (fun i => norm_le_pi_norm ξ i) t).1

theorem profile_mass (ξ : Fin k → ℝ) : 0 < ∫ t, profile ξ t :=
  integral_pos_of_integrable_nonneg_ne_zero (profile_diff ξ).continuous
    (profile_int ξ) (profile_nonneg ξ) (profile_ne ξ)

namespace Passage

theorem zero_width (h : P.σ = 0) (x a : ℝ) :
    U P.central 1 x a = NormedSpace.exp ((∫ t in a..x, profile P.ξ t) • cx P.B) := by
  let u := fun y => ∫ t in a..y, profile P.ξ t
  let Y := fun y => NormedSpace.exp (u y • cx P.B)
  have hd (y : ℝ) : HasDerivAt Y ((1:ℝ)⁻¹ • (P.central y * Y y)) y := by
    have hc := (profile_diff P.ξ).continuous
    have hu : HasDerivAt u (profile P.ξ y) y := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    simp only [inv_one,one_smul,central,h,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,
      neg_zero,free_zero,one_mul,mul_one,smul_mul_assoc]
    exact (hasDerivAt_exp_smul_const' (cx P.B) (u y)).scomp y hu
  have he := U_classical P.central_cont hd x a
  have h₀ : Y a = 1 := by simp [Y,u]
  rwa [h₀,mul_one] at he

theorem connector_zero (h : P.σ = 0) :
    P.connector = NormedSpace.exp ((∫ t, profile P.ξ t) • cx P.B) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  have hu : Tendsto (fun w : ℝ × ℝ => ∫ t in w.2..w.1, profile P.ξ t)
      (atTop ×ˢ atBot) (𝓝 (∫ t, profile P.ξ t)) :=
    intervalIntegral_tendsto_integral (profile_int P.ξ) tendsto_snd tendsto_fst
  apply Tendsto.limUnder_eq
  exact ((NormedSpace.exp_continuous.tendsto _).comp
    (hu.smul_const (cx P.B))).congr' (Eventually.of_forall fun w => (zero_width h w.1 w.2).symm)

end Passage
end Crossing
