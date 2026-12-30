module

public import Proofs.KreissInverse
public import Proofs.Slopes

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

open Spectral

/-- The difference of two successive vectors in the product of rational factors. -/
def diff (X : Mat n) (z : ℂ) := (2*z.re) • (shift X (-conj z))⁻¹

def factor (X : Mat n) (z : ℂ) := 1 - diff X z

theorem inverse_comm (hu : U.det ≠ 0) (hc : Commute X U) : Commute X U⁻¹ := by
  have hi := isUnit_iff_ne_zero.mpr hu
  change X*U⁻¹ = U⁻¹*X
  calc
    _ = U⁻¹*(U*X)*U⁻¹ := by rw [← mul_assoc,nonsing_inv_mul _ hi,one_mul]
    _ = _ := by rw [← hc.eq,← mul_assoc,mul_assoc _ U,mul_nonsing_inv _ hi,mul_one]

theorem diff_comm (hu : (shift X (-conj z)).det ≠ 0) : Commute X (diff X z) :=
  (inverse_comm hu ((Commute.refl X).sub_right ((Commute.one_right _).smul_right _))).smul_right _

theorem factor_comm (hu : (shift X (-conj z)).det ≠ 0) : Commute X (factor X z) :=
  (Commute.one_right _).sub_right (diff_comm hu)

theorem diff_eq (hu : (shift X (-conj z)).det ≠ 0) :
    shift X (-conj z) * diff X z = (2*z.re) • (1 : Mat n) := by
  rw [diff,mul_smul_comm,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu)]

theorem factor_eq (hu : (shift X (-conj z)).det ≠ 0) :
    shift X (-conj z) * factor X z = shift X z := by
  rw [factor,mul_sub,mul_one,diff_eq hu,← Complex.coe_smul,← Complex.add_conj,add_smul,
    shift,shift,neg_smul]
  abel

theorem diff_action (hu : (shift X (-conj z)).det ≠ 0) (v : Vec n) :
    act (diff X z) (act X v) = (2*z.re) • v - conj z • act (diff X z) v := by
  have h := diff_eq hu
  rw [shift,neg_smul,sub_neg_eq_add,add_mul,smul_mul_assoc,one_mul,(diff_comm hu).eq] at h
  rw [← act_mul,eq_sub_of_add_eq h,act_sub,smul_act,act_one,act_smul]

theorem inner_re (u v : Vec n) : inner ℝ u v = (inner ℂ u v).re := by
  rw [real_inner_coord,PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem complex_inner_self (z : ℂ) (v : Vec n) :
    inner ℝ v (z • v) = z.re*‖v‖^2 := by
  rw [inner_re,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem diff_energy (hu : (shift X (-conj z)).det ≠ 0) (v : Vec n) :
    inner ℝ (act (diff X z) v) (act (diff X z) (act X v)) =
      z.re * (‖v‖^2 - ‖act (factor X z) v‖^2) := by
  rw [diff_action hu,inner_sub_right,real_inner_smul_right,complex_inner_self,Complex.conj_re,
    factor,act_sub,act_one,norm_sub_sq_real,real_inner_comm v]
  ring

theorem stable.diff_bound (hs : stable X K) (hk : 0 < K) (hz : z.re < 0) :
    (shift X (-conj z)).det ≠ 0 ∧ ‖diff X z‖ ≤ 4*K := by
  have hp : 0 < (-conj z).re := by simpa
  obtain ⟨hi,hb⟩ := hs.inverse hk hp
  refine ⟨hi,?_⟩
  rw [diff,norm_smul]
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq
  rw [Real.norm_of_nonpos (by linarith : 2*z.re ≤ 0),Complex.neg_re,Complex.conj_re]
  field_simp [hz.ne]
  ring

end Kreiss
end Crossing
