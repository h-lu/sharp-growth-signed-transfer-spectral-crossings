module

public import Proofs.Twist
public import Proofs.GenSpaces

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Kreiss
variable {z w : ℂ} {U V W : Mat n}

def stable (X : Mat n) (K : ℝ) : Prop :=
  ∀ t ≥ (0:ℝ), ‖NormedSpace.exp (t • X)‖ ≤ K

def shift (X : Mat n) (z : ℂ) := X - z • (1 : Mat n)

theorem exp_scalar (n : ℕ) (z : ℂ) :
    NormedSpace.exp (z • (1 : Mat n)) = Complex.exp z • (1 : Mat n) := by
  have hc : Continuous (algebraMap ℂ (Mat n)) := by
    simp_rw [show (algebraMap ℂ (Mat n) : ℂ → Mat n) = fun z => z • (1 : Mat n) from
      funext Algebra.algebraMap_eq_smul_one]
    exact continuous_id.smul continuous_const
  simpa only [Algebra.algebraMap_eq_smul_one,← Complex.exp_eq_exp_ℂ] using
    (NormedSpace.map_exp (algebraMap ℂ (Mat n)) hc z).symm

theorem norm_shift (X : Mat n) (z : ℂ) (t : ℝ) :
    ‖NormedSpace.exp (t • shift X z)‖ =
      exp (-(t*z.re)) * ‖NormedSpace.exp (t • X)‖ := by
  have h : t • shift X z = (-(t:ℂ)*z) • (1 : Mat n) + t • X := by
    rw [shift,smul_sub,neg_mul,neg_smul,mul_smul,Complex.coe_smul,sub_eq_neg_add]
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  rw [h,NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
    exp_scalar,smul_mul_assoc,one_mul,norm_smul,Complex.norm_exp,neg_mul,
    Complex.neg_re,Complex.re_ofReal_mul]

theorem stable.shifted (h : stable X K) (hz : 0 ≤ z.re) : stable (shift X z) K := by
  intro t ht
  rw [norm_shift]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht hz)))).trans (h t ht)

theorem exp_integral (X : Mat n) (t : ℝ) :
    X * (∫ u : ℝ in 0..t, NormedSpace.exp (u • X)) = NormedSpace.exp (t • X) - 1 := by
  let f := fun u : ℝ => NormedSpace.exp (u • X)
  have hc : Continuous f := (differentiable_exp_smul_const X (𝕂 := ℝ)).continuous
  let L := ContinuousLinearMap.mul ℝ (Mat n) X
  change L (∫ u in 0..t, f u) = _
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun u => L (f u)) (fun u _ => hasDerivAt_exp_smul_const' X u)
    ((L.continuous.comp hc).intervalIntegrable 0 t)
  simpa [f] using hd

theorem decay_integral (ha : 0 < a) (t : ℝ) :
    (∫ u : ℝ in 0..t, exp (-(u*a))) ≤ 1/a := by
  have hd (u : ℝ) : HasDerivAt (fun v => -(exp (-(v*a)))/a) (exp (-(u*a))) u := by
    convert ((((hasDerivAt_id' u).mul_const a).neg.exp).neg.div_const a) using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous (fun u => exp (-(u*a)))).intervalIntegrable 0 t)]
  simp only [zero_mul,neg_zero,exp_zero,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

end Kreiss
end Crossing
