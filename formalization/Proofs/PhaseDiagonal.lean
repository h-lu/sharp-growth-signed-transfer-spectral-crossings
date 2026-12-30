module

public import Proofs.Mixing
public import Proofs.Duhamel

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

namespace Terminal
def speed (T : Terminal n) (l : Fin n) (t : ℝ) :=
  T.Λ t l l / (T.ε:ℂ) - T.D t l l

def osc (T : Terminal n) (x t : ℝ) :=
  Matrix.diagonal fun l => Complex.exp (∫ u in x..t,T.speed l u)

theorem osc_initial (T : Terminal n) (x : ℝ) : T.osc x x = 1 := by simp [osc]
theorem osc_final (T : Terminal n) (x : ℝ) : T.osc x T.b = (T.phase x)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [phase,osc,diagonal_mul_diagonal]
  simp [speed,← Complex.exp_add]

theorem phase_det (T : Terminal n) (x : ℝ) : (T.phase x).det ≠ 0 := by
  rw [phase,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _

theorem osc_diag (T : Terminal n) (x t : ℝ) : T.G.diag (T.osc x t) = T.osc x t :=
  Groups.diag_iff.mpr fun _ _ h => Matrix.diagonal_apply_ne _ (fun e => h (congrArg _ e))

namespace data
variable (h : T.data M L g F H₀)
include h

theorem Dentry_cont (l : Fin n) : ContinuousOn (fun t => T.D t l l) (Icc T.c T.b) :=
  (Matrix.entryLinearMap ℝ ℂ l l).toContinuousLinearMap.continuous.comp_continuousOn
    (h.frame.continuousD h.sep.cb)

theorem speed_cont (l : Fin n) : ContinuousOn (T.speed l) (Icc T.c T.b) :=
  (((Matrix.entryLinearMap ℝ ℂ l l).toContinuousLinearMap.continuous.comp_continuousOn
    h.reg.continuous).div_const _).sub (h.Dentry_cont l)

theorem osc_deriv (hp : eigenFrame T.G T.A T.P T.c T.b F)
    (hx : x ∈ Icc T.c T.b) (ht : t ∈ Icc T.c T.b) :
    HasDerivWithinAt (T.osc x) ((T.ε⁻¹ • T.Λ t - T.diagonalD t) * T.osc x t) (Icc T.c T.b) t := by
  have he : T.ε⁻¹ • T.Λ t - T.diagonalD t = Matrix.diagonal fun l => T.speed l t := by
    ext i j
    rw [lambda_diag hp ht,Matrix.sub_apply,Matrix.smul_apply,diagonalD,diagonal_apply,diagonal_apply,
      diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [speed,Complex.real_smul,div_eq_mul_inv,mul_comm]
    simp [hij]
  rw [he]
  apply deriv_of_entries
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [osc,diagonal_mul,diagonal_apply_eq]
    rw [mul_comm]
    exact (Green.primitive (h.speed_cont i) hx ht).cexp
  simp only [osc,diagonal_mul,diagonal_apply_ne _ hij,mul_zero]
  exact hasDerivWithinAt_const _ _ _


def phaseCost (L F : ℝ) := F*F * |L|

theorem osc_block (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hp : eigenFrame T.G T.A T.P T.c T.b F) (hx : x ∈ Icc T.c T.b) (ht : t ∈ Icc x T.b)
    (i : ℕ) :
    ‖block T.G (T.osc x t) i‖ ≤ exp (low T.G T.A i t x / T.ε + phaseCost L F) := by
  have ht' : t ∈ Icc T.c T.b := ⟨hx.1.trans ht.1,ht.2⟩
  rw [block,rect,osc,Matrix.submatrix_diagonal _ _ Subtype.val_injective,
    Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro l
  let k := l.val
  have hu : ∀ u ∈ uIoc x t, ‖T.D u k k‖ ≤ F*F := by
    intro y hy
    exact (entry_le _ _ _).trans (h.frame.normD (uIcc_subset_Icc hx ht' (uIoc_subset_uIcc hy)))
  have hw : |t-x| ≤ |L| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact ((sub_le_sub ht.2 hx.1).trans h.sep.length').trans (le_abs_self _)
  have hd := (Complex.abs_re_le_norm _).trans
    ((intervalIntegral.norm_integral_le_of_norm_le_const hu).trans
      (mul_le_mul_of_nonneg_left hw (mul_self_nonneg F)))
  have hΛ : ContinuousOn (fun y => T.Λ y k k) (Icc T.c T.b) :=
    (Matrix.entryLinearMap ℝ ℂ k k).toContinuousLinearMap.continuous.comp_continuousOn h.reg.continuous
  have hi := Green.int_sub hΛ hx ht'
  have hh : (∫ u in x..t,T.Λ u k k).re = low T.G T.A i t x := by
    refine (Complex.reCLM.intervalIntegral_comp_comm hi).symm.trans
      (intervalIntegral.integral_congr ?_)
    intro y hy
    have ha := h.lambda_re hs hp (uIcc_subset_Icc hx ht' hy) l.val
    rw [Groups.group_part l] at ha
    exact ha
  change ‖Complex.exp (∫ y in x..t,T.Λ y k k / (T.ε:ℂ) - T.D y k k)‖ ≤ _
  rw [Complex.norm_exp,exp_le_exp,intervalIntegral.integral_sub (hi.div_const _)
    (Green.int_sub (h.Dentry_cont k) hx ht'),intervalIntegral.integral_div,Complex.sub_re,
    Complex.div_ofReal_re,hh]
  rw [sub_eq_add_neg]
  exact add_le_add_right ((neg_le_abs _).trans hd) _

end data
end Terminal
end Crossing

