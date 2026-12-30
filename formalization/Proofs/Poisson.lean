module

public import Proofs.CellMass
public import Proofs.ScalarFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace ScalarExample

def ramp (m : ℕ) : Path m := fun x => x • (1 : Mat m)

def base (P : Mesh) : ℝ := ∫ u in (0 : ℝ)..1, P.leftSample id u

def complexRamp (P : Mesh) (ζ : ℂ) (u : ℝ) :=
  ((P.leftSample id u : ℝ) : ℂ) + ζ * (P.lag u : ℂ)

theorem ofReal_int {a b : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun u => (f u : ℂ)) volume a b :=
  intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrableOn_comp hf.def')

theorem complexRamp_int (P : Mesh) (ζ : ℂ) :
    IntervalIntegrable (complexRamp P ζ) volume 0 1 :=
  (ofReal_int (P.leftSample_int id _ _)).add ((ofReal_int (P.lag_int _ _)).const_mul ζ)

theorem base_mass (P : Mesh) : base P + P.mass = 1/2 := by
  unfold base Mesh.mass Mesh.lag
  rw [intervalIntegral.integral_sub (f := fun u : ℝ => u) (continuous_id.intervalIntegrable _ _)
    (P.leftSample_int id _ _), integral_id]
  ring

theorem complexRamp_integral (P : Mesh) (ζ : ℂ) :
    (∫ u in (0 : ℝ)..1, complexRamp P ζ u) = base P + ζ * (P.mass : ℂ) := by
  unfold complexRamp
  rw [intervalIntegral.integral_add (ofReal_int (P.leftSample_int id _ _))
    ((ofReal_int (P.lag_int _ _)).const_mul ζ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  rfl

theorem ramp_background (P : Mesh) (m : ℕ) (u : ℝ) :
    background P (ramp m) u = ((P.leftSample id u : ℝ) : ℂ) • (1 : Mat m) := by
  rw [← real_scalar, Mesh.leftSample, Finset.sum_smul, background]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [ramp]

theorem ramp_interp (P : Mesh) (m : ℕ) (ζ : ℂ) :
    interp (ramp m) (background P (ramp m)) ζ = scalarPath m (complexRamp P ζ) := by
  funext u
  simp only [interp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ramp_background, scalarPath,
    complexRamp, Mesh.lag, Complex.ofReal_sub, add_smul, sub_smul, mul_smul]
  rw [ramp, real_scalar]

theorem ramp_U (m : ℕ) (ε : ℝ) :
    U (ramp m) ε 1 0 = ((Real.exp (1/2/ε) : ℝ) : ℂ) • (1 : Mat m) := by
  have he : ramp m = scalarPath m (fun y => (y : ℂ)) :=
    funext (fun u => real_scalar _ _)
  rw [he, scalar_U m zero_le_one
    (ofReal_int (f := fun u : ℝ => u) (continuous_id.intervalIntegrable 0 1))
    left_mem_uIcc right_mem_uIcc, intervalIntegral.integral_ofReal, integral_id,
    Complex.ofReal_exp]
  norm_num

theorem ramp_S {m : ℕ} (hm : 1 ≤ m) : S (ramp m) 1 1 0 = 1/2 := by
  have he : ∀ x, sigma 1 (ramp m x) = x := fun x => by
    rw [ramp, real_scalar, scalar_sigma, Complex.ofReal_re, min_eq_left hm, Nat.cast_one, one_mul]
  simp only [S, he, integral_id]
  norm_num

theorem ramp_family (P : Mesh) (m : ℕ) (ε : ℝ) (ζ : ℂ) :
    family P (ramp m) ε 1 1 0 ζ =
      ((Real.exp (base P / ε) : ℂ) * Complex.exp (ζ * (↑(P.mass / ε) : ℂ))) •
        (1 : Compound m 1) := by
  rw [family, ramp_interp, scalar_U m zero_le_one (complexRamp_int P ζ)
    left_mem_uIcc right_mem_uIcc, complexRamp_integral, wedge1_smul, wedge_one,
    Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  rw [add_div, ← mul_div_assoc]




def poisson (p : ℝ) (N : ℕ) := ∑ k ∈ Finset.range (N+1), p^k / (k.factorial : ℝ)

theorem ramp_coeff (P : Mesh) (m : ℕ) (ε : ℝ) (k : ℕ) :
    coefficient P (ramp m) ε 1 k 1 0 =
      ((Real.exp (base P / ε) * ((P.mass/ε)^k / k.factorial) : ℝ) : ℂ) •
        (1 : Compound m 1) := by
  let v := fun i : ℕ =>
    ((Real.exp (base P / ε) * ((P.mass/ε)^i / i.factorial) : ℝ) : ℂ) •
      (1 : Compound m 1)
  have hs : ∀ ζ : ℂ, HasSum (fun i : ℕ => ζ^i • v i) (family P (ramp m) ε 1 1 0 ζ) := by
    intro ζ
    rw [ramp_family, Complex.exp_eq_exp_ℂ]
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (ζ * (↑(P.mass/ε) : ℂ))
    apply ((h.mul_left (Real.exp (base P / ε) : ℂ)).smul_const (1 : Compound m 1)).congr_fun
    intro i
    simp only [v, smul_smul, NormedSpace.expSeries_apply_eq_div]
    push_cast
    rw [mul_pow]
    congr 1
    ring
  exact (entire_of_series hs).2 k

theorem ramp_trunc (P : Mesh) (m : ℕ) (ε : ℝ) (N : ℕ) :
    truncation P (ramp m) ε 1 N 1 0 =
      ((Real.exp (base P / ε) * poisson (P.mass/ε) N : ℝ) : ℂ) •
        (1 : Compound m 1) := by
  simp only [truncation, ramp_coeff, poisson, Finset.mul_sum, Complex.ofReal_sum,
    Finset.sum_smul]

theorem ramp_error {m : ℕ} (hm : 1 ≤ m) (P : Mesh) (ε : ℝ) (N : ℕ) :
    tailError P (ramp m) ε 1 N 1 0 =
      Real.exp (-(P.mass/ε)) * |Real.exp (P.mass/ε) - poisson (P.mass/ε) N| := by
  have : Nonempty (Index m 1) := ⟨Fin.castLEOrderEmb hm⟩
  have hbase : Real.exp (1/2/ε) = Real.exp (base P / ε) * Real.exp (P.mass/ε) := by
    rw [← Real.exp_add, ← add_div, base_mass]
  rw [tailError, ramp_U, ramp_S hm, wedge1_smul, wedge_one, ramp_trunc, ← sub_smul,
    norm_smul, norm_one, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hbase, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
    ← mul_assoc, ← Real.exp_add]
  rw [← add_div, show -(1/2) + base P = -P.mass by linarith [base_mass P], neg_div]

theorem first_omitted {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    ((N+1).factorial : ℝ)⁻¹ ≤ |Real.exp p - poisson p N| := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one.trans hp) (N+1+1)
  rw [Finset.sum_range_succ] at h
  refine le_trans ?_ (le_abs_self _)
  unfold poisson
  apply le_sub_iff_add_le'.mpr
  refine le_trans (add_le_add_right ?_ _) h
  rw [← one_div]
  exact div_le_div_of_nonneg_right (one_le_pow₀ hp) (by positivity)

end ScalarExample
end Crossing

