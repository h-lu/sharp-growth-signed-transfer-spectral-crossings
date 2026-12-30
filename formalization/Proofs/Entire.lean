module

public import Proofs.Series

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- From an everywhere convergent vector-valued power expansion, recover
exactly the factorial normalization used by the paper. -/
theorem entire_of_series {f : ℂ → E} {v : ℕ → E}
    (hs : ∀ z : ℂ, HasSum (fun k : ℕ => z^k • v k) (f z)) :
    AnalyticOnNhd ℂ f univ ∧ ∀ k : ℕ, (k.factorial : ℂ)⁻¹ • iteratedDeriv k f 0 = v k := by
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (v k)
  have hrad : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨C,hC⟩ := (hs (r : ℝ)).summable.tendsto_atTop_zero.norm.bddAbove_range
    apply p.le_radius_of_bound C
    intro k
    have h : ‖((r : ℝ) : ℂ)^k • v k‖ ≤ C := hC (mem_range_self k)
    simpa only [p, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg, mul_comm] using h
  have hp : HasFPowerSeriesOnBall f p 0 ⊤ := by
    refine ⟨hrad.ge, by simp, fun {y} _ => ?_⟩
    simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, zero_add]
    exact hs y
  constructor
  · simpa only [Metric.eball_top] using hp.analyticOnNhd
  intro k
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [iteratedDeriv_eq_iteratedFDeriv, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one,
    one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hk]

end

namespace Volterra
variable {n : ℕ} {A : Path n} {a b t x : ℝ}

theorem term_scale (A : Path n) (ε t : ℝ) (ζ : ℂ) (k : ℕ) :
    ∀ u, term (ζ • A) ε t k u = ζ^k • term A ε t k u := by
  induction k with
  | zero => intro u; rw [term, term, pow_zero, one_smul]
  | succ k ih =>
    intro u
    rw [term, term]
    simp only [ih, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul,
      intervalIntegral.integral_smul]
    exact smul_comm ..

theorem U_series (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) (ζ : ℂ) :
    HasSum (fun k : ℕ => ζ^k • term A ε t k x) (U (ζ • A) ε x t) := by
  have h := (norm_summable (hA.smul ζ) ht hx ε).of_norm.hasSum
  unfold U
  simp only [term_scale] at h ⊢
  exact h

end Volterra
end Crossing

