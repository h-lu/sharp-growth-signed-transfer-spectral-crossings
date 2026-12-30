module

public import Proofs.Liouville

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ} {x : ℝ} {z : ℂ}

def additiveMap (n j : ℕ) : Mat n →L[ℂ] Compound n j :=
  fderiv ℂ (wedge (n := n) j) 1

theorem wedge_deriv (j : ℕ) (B : Mat n) :
    HasDerivAt (fun z : ℂ => wedge j ((1 : Mat n) + z • B)) (additiveMap n j B) 0 := by
  have h := ((wedge_smooth (s := 1) n j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 (deriv_shift_one B)
  simp only [zero_smul, add_zero] at h
  exact h

theorem additive_eq (j : ℕ) (B : Mat n) : additive j B = additiveMap n j B :=
  (wedge_deriv j B).deriv

theorem fderiv_wedge_mul (j : ℕ) (A Y : Mat n) :
    fderiv ℂ (wedge j) Y (A * Y) = additive j A * wedge j Y := by
  have h := ((wedge_smooth (s := 1) n j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 ((deriv_shift_one A).mul_const Y)
  have h' := (wedge_deriv j A).mul_const (wedge j Y)
  simp only [Function.comp_def, wedge_mul, zero_smul, add_zero, one_mul] at h
  rw [additive_eq]
  exact h.unique h'

theorem fderiv_wedge_mul_right (j : ℕ) (A Y : Mat n) :
    fderiv ℂ (wedge j) Y (Y * A) = wedge j Y * additive j A := by
  have h := ((wedge_smooth (s := 1) n j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 ((deriv_shift_one A).const_mul Y)
  have h' := (wedge_deriv j A).const_mul (wedge j Y)
  simp only [Function.comp_def, wedge_mul, zero_smul, add_zero, mul_one] at h
  rw [additive_eq]
  exact h.unique h'

theorem deriv_wedge_path (j : ℕ) {Y : Path n} {c : ℝ} {V : Mat n}
    (hd : HasDerivAt Y (c • V) x) :
    HasDerivAt (fun u => wedge j (Y u)) (c • fderiv ℂ (wedge j) (Y x) V) x := by
  have h := (((wedge_smooth (s := 1) n j).differentiable one_ne_zero (Y x)).hasFDerivAt.restrictScalars
    ℝ).comp_hasDerivAt x hd
  rw [map_smul] at h
  exact h

end Crossing

