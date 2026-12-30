module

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
def arg (P : Passage n k) (l x : ℝ) := x * (√l/P.σ)
def moved (P : Passage n k) (l t x : ℝ) := P.free (l*x^2/2) * U P.central 1 (P.arg l x) t

theorem arg_eq (P : Passage n k) (l x : ℝ) : x/(P.σ*√(1/l)) = P.arg l x := by
  rw [one_div,sqrt_inv,arg,div_eq_mul_inv,div_eq_mul_inv, _root_.mul_inv_rev,inv_inv]

theorem arg_sq (hs : 0 < P.σ) (hl : 0 < l) (x : ℝ) :
    P.σ^2 * (P.arg l x)^2 / 2 = l*x^2/2 := by
  rw [arg,mul_pow,div_pow,sq_sqrt hl.le]
  field_simp

theorem inner_deriv (P : Passage n k) (l t x : ℝ) :
    HasDerivAt (fun y => U P.central 1 (P.arg l y) t)
      ((√l/P.σ) • (P.central (P.arg l x) * U P.central 1 (P.arg l x) t)) x := by
  have h : HasDerivAt (P.arg l) (√l/P.σ) x := by
    unfold arg
    simpa using! (hasDerivAt_id' x).mul_const (√l/P.σ)
  exact (Whole.forward_one P.central_cont _ _).scomp x h

theorem exterior_deriv (P : Passage n k) (l x : ℝ) :
    HasDerivAt (fun y => P.free (l*y^2/2)) ((l*x) • (cx P.D * P.free (l*x^2/2))) x := by
  have h : HasDerivAt (fun y : ℝ => l*y^2/2) (l*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul l).div_const 2 using 1
    ring
  exact (P.free_deriv _).scomp x h

theorem conjugate_cancel (hs : 0 < P.σ) (hl : 0 < l) (x : ℝ) :
    P.free (l*x^2/2) * P.central (P.arg l x) =
      profile P.ξ (P.arg l x) • (cx P.B * P.free (l*x^2/2)) := by
  unfold central
  rw [arg_sq hs hl,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    free_cancel,Matrix.one_mul]

theorem moved_deriv (hs : 0 < P.σ) (hl : 0 < l) (x t : ℝ) :
    HasDerivAt (P.moved l t) ((1/l)⁻¹ • (P.A (1/l) x * P.moved l t x)) x := by
  have hp := Real.sqrt_pos.mpr hl
  have hh : l * √(1/l) = √l := by
    rw [one_div,sqrt_inv,← div_eq_mul_inv,div_eq_iff hp.ne',← sq,sq_sqrt hl.le]
  unfold moved
  convert (P.exterior_deriv l x).fun_mul (P.inner_deriv l t x) using 1
  simp only [A,Matrix.add_mul,Matrix.smul_mul,smul_add,smul_smul,
    Matrix.mul_smul,one_div,inv_inv]
  rw [← Matrix.mul_assoc (P.free _) (P.central _),conjugate_cancel hs hl,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,smul_smul]
  rw [← one_div, P.arg_eq]
  rw [← mul_assoc l (_ / P.σ),← mul_div_assoc,hh]

theorem exact_eq (hs : 0 < P.σ) (hl : 0 < l) (x : ℝ) :
    P.exact l x = P.free (l*x^2/2) * U P.central 1 (P.arg l x) (P.arg l (-1)) * P.free (-l/2) := by
  have h := U_classical (P.cont_A (1/l)) (Y := P.moved l (P.arg l (-1)))
    (fun t => moved_deriv hs hl t _) x (-1)
  rw [moved,U_aa,Matrix.mul_one,show l*(-1:ℝ)^2/2 = l/2 by ring] at h
  rw [neg_div,← show P.moved l (P.arg l (-1)) x =
    P.free (l*x^2/2) * U P.central 1 (P.arg l x) (P.arg l (-1)) from rfl,
    ← h,Matrix.mul_assoc,free_cancel,Matrix.mul_one]
  rfl

end Passage
end Crossing

