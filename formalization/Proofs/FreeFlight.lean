module

public import Proofs.Scattering
public import Proofs.CoarseNorm
public import Proofs.Twist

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

theorem matrix_exp_flow (X : Mat n) (s : ℝ) :
    NormedSpace.exp (s • X) = U (fun _ => X) 1 s 0 := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X))
      ((1:ℝ)⁻¹ • (X * NormedSpace.exp (t • X))) t := by simpa using hasDerivAt_exp_smul_const' X t
  simpa using (U_classical continuous_const hd s 0).symm

theorem matrix_exp_bound (X : Mat n) (s : ℝ) : ‖NormedSpace.exp (s • X)‖ ≤ exp (|s| * ‖X‖) := by
  rw [matrix_exp_flow,mul_comm]
  apply le_trans (coarse_U zero_lt_one (norm_nonneg X) (continuous_const.integrableOn_Icc
    (f := fun _ : ℝ => X) (a := min s 0) (b := max s 0)) (fun _ _ => le_rfl) (L := |s|)
    ?_ ⟨min_le_right _ _,le_max_right _ _⟩ ⟨min_le_left _ _,le_max_left _ _⟩)
  · rw [div_one]
  rcases le_total s 0 with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos h,zero_sub]
  rw [min_eq_right h,max_eq_left h,abs_of_nonneg h,sub_zero]

theorem matrix_exp_add (X : Mat n) (s t : ℝ) :
    NormedSpace.exp ((s+t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)

theorem matrix_exp_real (hr : realMat X) (s : ℝ) : realMat (NormedSpace.exp (s • X)) := by
  rw [matrix_exp_flow]
  exact Whole.real continuous_const (fun _ => hr) _ _ _

namespace Passage

theorem free_add (P : Passage n k) (s t : ℝ) : P.free (s+t) = P.free s * P.free t :=
  matrix_exp_add _ _ _

@[simp] theorem free_zero (P : Passage n k) : P.free 0 = 1 := by simp [free]
@[simp] theorem free_cancel (P : Passage n k) (s : ℝ) : P.free s * P.free (-s) = 1 := by
  rw [← free_add,add_neg_cancel,free_zero]
@[simp] theorem free_cancel' (P : Passage n k) (s : ℝ) : P.free (-s) * P.free s = 1 := by
  rw [← free_add,neg_add_cancel,free_zero]

theorem free_det (P : Passage n k) (s : ℝ) : (P.free s).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (P.free_cancel s)
theorem free_inv (P : Passage n k) (s : ℝ) : (P.free s)⁻¹ = P.free (-s) :=
  Matrix.inv_eq_right_inv (P.free_cancel s)

theorem free_bound (P : Passage n k) (s : ℝ) :
    ‖P.free s‖ ≤ exp (|s| * ‖P.D‖) := by
  simpa only [free,cx_norm] using matrix_exp_bound (cx P.D) s

theorem free_real (P : Passage n k) (s : ℝ) : realMat (P.free s) :=
  matrix_exp_real (real_cx _) _

theorem free_deriv (P : Passage n k) (t : ℝ) : HasDerivAt P.free (cx P.D * P.free t) t :=
  hasDerivAt_exp_smul_const' _ _

theorem free_cont (P : Passage n k) : Continuous P.free :=
  continuous_iff_continuousAt.mpr fun t => (P.free_deriv t).continuousAt

theorem free_smooth (P : Passage n k) : ContDiff ℝ ⊤ P.free := by
  have ha : AnalyticOnNhd ℝ (NormedSpace.exp (𝔸 := Mat n)) Set.univ :=
    fun x _ => NormedSpace.exp_analytic x
  exact (ha.contDiff).comp (contDiff_id.smul contDiff_const)

theorem central_real (P : Passage n k) (t : ℝ) : realMat (P.central t) :=
  (((P.free_real _).mul (real_cx _)).mul (P.free_real _)).smul _

end Passage
end Crossing

