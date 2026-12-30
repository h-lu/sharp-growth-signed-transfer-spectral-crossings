module

public import Proofs.WitnessLift
public import Proofs.SpinFlow
public import Proofs.Concave

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}
open Spin
variable {T : Mat 2}

def core : Mat 2 := Spin.J + (3/5 : ℝ) • Spin.D
def pairBasis : Mat 2 :=
  !![1,1; (3-4*Complex.I)/5,(3+4*Complex.I)/5]
def pairValues : Fin 2 → ℂ := ![4*Complex.I/5,-4*Complex.I/5]

theorem base_diag : core * pairBasis = pairBasis * diagonal pairValues := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [core,J_eq,Spin.D,Complex.real_smul,pairBasis,pairValues,Matrix.mul_diagonal,
      Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem base_det : pairBasis.det ≠ 0 := by
  have he : pairBasis.det = 8*Complex.I/5 := by
    norm_num [det_fin_two,pairBasis]
    ring
  rw [he]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)

def rotationCost := 1 + ‖Spin.J‖
def basisCost := max 1 (max (rotationCost*‖pairBasis‖) (‖pairBasis⁻¹‖*rotationCost))

theorem rotationCost_pos : 0 < rotationCost := by unfold rotationCost;positivity
theorem basisCost_one : 1 ≤ basisCost := le_max_left _ _

theorem spin_norm (x : ℝ) : ‖Spin.R x‖ ≤ rotationCost := by
  rw [Spin.formula]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (abs_cos_le_one x) (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one x))

def turn (T : Mat 2) (ω x : ℝ) := Spin.R (ω*x) * T * Spin.R (-(ω*x))
def pulse (ε ω : ℝ) : Path 2 := fun x => (ε*ω) • turn core ω x

theorem pulse_eq (ε ω x : ℝ) :
    pulse ε ω x = (ε*ω) • field (1/ω) (3/5) x := by
  rw [pulse,turn,field,Spin.conjugated,one_div,div_inv_eq_mul,mul_comm x,core]

theorem pulse_real (ε ω x : ℝ) : realMat (pulse ε ω x) := by
  rw [pulse_eq]
  exact (field_real _ _ _).smul _

theorem pulse_imaginary (ε ω x : ℝ) : imaginary (pulse ε ω x) basisCost := by
  let t := ω*x
  let P := pairBasis
  refine ⟨Spin.R t * P,P⁻¹ * Spin.R (-t),(ε*ω) • pairValues,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc P,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr base_det),
      one_mul,Spin.R_mul]
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (spin_norm t) (norm_nonneg _)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (spin_norm _) (norm_nonneg _)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  · intro i
    fin_cases i <;> norm_num [pairValues,Complex.real_smul,Complex.div_ofNat_re,Complex.div_ofNat_im]
  change ((ε*ω) • (Spin.R t * core * Spin.R (-t))) * (Spin.R t * pairBasis) = _
  rw [smul_mul_assoc,← mul_assoc, mul_assoc _ (Spin.R (-t)),R_mul',mul_one,
    mul_assoc,base_diag,diagonal_smul,mul_smul_comm,mul_assoc]

end Frozen
end Crossing
