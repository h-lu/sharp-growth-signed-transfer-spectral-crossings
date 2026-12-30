module

public import Proofs.Twist

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spin
open Real Matrix
variable {ε d s x t : ℝ}

def J := rotationUnit 2 0
def D : Mat 2 := !![1,0;0,-1]
def R (x : ℝ) := NormedSpace.exp (x • J)
def rotating : Path 2 := fun x => R x * D * R (-x)
def field (ε d : ℝ) : Path 2 := fun x => J + d • rotating (x/ε)

theorem J_eq : J = !![0,-1;1,0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [J,rotationUnit]

theorem J_sq : J * J = -1 := by
  rw [J_eq]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem R_zero : R 0 = 1 := by simp [R,NormedSpace.exp_zero]

theorem deriv_R (x : ℝ) : HasDerivAt R (J * R x) x := hasDerivAt_exp_smul_const' _ _

theorem formula (x : ℝ) : R x = cos x • (1 : Mat 2) + sin x • J := by
  let Y := fun x => cos x • (1 : Mat 2) + sin x • J
  have hy (t) : HasDerivAt Y ((1:ℝ)⁻¹ • (J * Y t)) t := by
    simp only [inv_one,one_smul,Y,mul_add,mul_smul_comm,mul_one,J_sq,smul_neg]
    rw [add_comm,← neg_smul]
    exact ((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)
  have hr (t) : HasDerivAt R ((1:ℝ)⁻¹ • (J * R t)) t := by simpa using deriv_R t
  have h₁ := U_classical (A := fun _ => J) continuous_const hr x 0
  have h₂ := U_classical (A := fun _ => J) continuous_const hy x 0
  rw [R_zero,mul_one] at h₁
  rw [← h₁]
  simpa [Y] using h₂

theorem R_cont (k : ℕ) : ContDiff ℝ k R := by
  rw [show R = _ from funext formula]
  fun_prop

theorem R_real (x : ℝ) : realMat (R x) := by
  have hj : realMat J := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [J_eq]
  rw [formula]
  exact ((real_one _).smul _).add (hj.smul _)

theorem field_real (ε d x : ℝ) : realMat (field ε d x) := by
  have hj : realMat J := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [J_eq]
  have hd : realMat D := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [D]
  exact hj.add (((R_real _).mul hd |>.mul (R_real _)).smul d)

theorem R_comm (x : ℝ) : R x * J = J * R x := by
  rw [formula]
  simp [add_mul,mul_add]

theorem R_mul (x : ℝ) : R x * R (-x) = 1 := by
  rw [formula,formula,Real.sin_neg,Real.cos_neg]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,J_sq,
    smul_add,smul_smul,smul_neg]
  simp only [neg_mul,neg_smul,neg_neg]
  have h := congrArg (fun b : ℝ => b • (1 : Mat 2)) (Real.sin_sq_add_cos_sq x)
  simp only [add_smul,one_smul,pow_two] at h
  rw [mul_comm (cos x) (sin x)]
  refine Eq.trans ?_ h
  abel

theorem R_mul' (x : ℝ) : R (-x) * R x = 1 := by simpa using R_mul (-x)

theorem R_coord (x : ℝ) :
    act (R x) (coord 2 0) = cos x • coord 2 0 + sin x • coord 2 1 := by
  rw [formula,act_add,smul_act,smul_act,act_one]
  have he : act J (coord 2 0) = coord 2 1 := by
    ext i : 1
    change ∑ j, J i j * coord 2 0 j = _
    fin_cases i <;> simp [coord,J_eq]
  rw [he]

theorem R_coord_norm (x : ℝ) : ‖act (R x) (coord 2 0)‖ = 1 := by
  rw [R_coord,EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two,coord,-Complex.ofReal_sin,-Complex.ofReal_cos,sq_abs,Complex.norm_real,add_comm]

theorem rotating_smooth (k : ℕ) : ContDiff ℝ k rotating :=
  ((R_cont k).mul contDiff_const).mul ((R_cont k).comp contDiff_id.neg)

theorem rotating_per : Function.Periodic rotating (2*π) := by
  intro x
  simp only [rotating,formula,Real.sin_neg,Real.cos_neg,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem field_cont (ε d : ℝ) : Continuous (field ε d) :=
  continuous_const.add (((rotating_smooth 0).continuous.comp
    (continuous_id'.div_const ε)).const_smul d)


theorem conjugated (t d : ℝ) :
    J + d • rotating t = R t * (J + d • D) * R (-t) := by
  rw [mul_add,R_comm,add_mul,mul_assoc,R_mul,mul_one,mul_smul_comm,smul_mul_assoc]
  rfl

theorem field_roots (ε x : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) :
    roots (field ε d x) =
      ({Complex.I * (√(1-d^2) : ℂ), -Complex.I * (√(1-d^2) : ℂ)} : Multiset ℂ) := by
  let z := Complex.I * (√(1-d^2) : ℂ)
  have hz : z^2 = -(1-(d:ℂ)^2) := by
    unfold z
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by nlinarith [hd.1,hd.2])]
    simp
  have hl : labels (J+d • D) ![z,-z] := by
    rw [labels_iff_det]
    intro w
    simp [det_fin_two,Fin.prod_univ_two,D,J_eq,Complex.real_smul]
    linear_combination hz
  have he : roots (field ε d x) = roots (J+d • D) := by
    unfold roots field
    rw [conjugated,charpoly_mul_comm,← mul_assoc,R_mul',one_mul]
  rw [he,← hl,tuple_multiset]
  simp [List.ofFn_succ,z,neg_mul]
  rfl

end Spin
end Crossing
