module

public import Proofs.KreissExponential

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

theorem small_exp (hk : 0 < K) (hs : stable X K) (hz : 0 < z.re) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖NormedSpace.exp (t • shift X z)‖ ≤ 1/2 := by
  let t := 2*K/z.re
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t,ht,?_⟩
  rw [norm_shift,exp_neg,show t*z.re = 2*K by exact div_mul_cancel₀ _ hz.ne']
  apply (mul_le_mul_of_nonneg_left (hs t ht) (by positivity)).trans
  rw [inv_mul_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (2*K)]

theorem stable.integral (hs : stable X K) (hz : 0 < z.re) (ht : 0 ≤ t) :
    ‖∫ u : ℝ in 0..t, NormedSpace.exp (u • shift X z)‖ ≤ K/z.re := by
  have hc : IntervalIntegrable (fun u => exp (-(u*z.re))) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  apply (intervalIntegral.norm_integral_le_of_norm_le ht _ (hc.mul_const K)).trans
  · rw [intervalIntegral.integral_mul_const]
    have hk := (norm_nonneg _).trans (hs 0 le_rfl)
    exact (mul_le_mul_of_nonneg_right (decay_integral hz t) hk).trans_eq (by ring)
  exact Eventually.of_forall fun u hu => by
    rw [norm_shift]
    exact mul_le_mul_of_nonneg_left (hs u hu.1.le) (exp_pos _).le

theorem det_shift_ne {Y : Mat n} (h : X*Y = Z-1) (hz : ‖Z‖ ≤ 1/2) : X.det ≠ 0 := by
  have hu := (isUnit_one_sub_of_norm_lt_one (hz.trans_lt (by norm_num : (1:ℝ)/2 < 1))).neg
  rw [neg_sub,← h,isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero] at hu
  exact left_ne_zero_of_mul hu

theorem stable.inverse (hs : stable X K) (hk : 0 < K) (hz : 0 < z.re) :
    (shift X z).det ≠ 0 ∧ ‖(shift X z)⁻¹‖ ≤ 2*K/z.re := by
  obtain ⟨t,ht,he⟩ := small_exp hk hs hz
  have hu := det_shift_ne (exp_integral _ t) he
  refine ⟨hu,?_⟩
  let W := shift X z
  let E := NormedSpace.exp (t • W)
  let Y := ∫ u : ℝ in 0..t, NormedSpace.exp (u • W)
  have hy : ‖Y‖ ≤ K/z.re := hs.integral hz ht
  have hi : W⁻¹ = W⁻¹ * E - Y := by
    have h := congrArg (fun M => W⁻¹ * M) (exp_integral W t)
    change W⁻¹*(W*Y) = W⁻¹*(E-1) at h
    rw [← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),one_mul,mul_sub,mul_one] at h
    rw [h,sub_sub_cancel]
  have hl := (congrArg norm hi).le.trans ((norm_sub_le _ _).trans
    (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hy))
  change ‖W⁻¹‖ ≤ _
  rw [mul_div_assoc]
  linarith

theorem stable.roots (hs : stable X K) (hk : 0 < K) (hz : z ∈ Crossing.roots X) :
    z.re ≤ 0 := by
  by_contra! h
  apply (hs.inverse hk h).1
  have he : (z • (1 : Mat n) - X).det = 0 := by
    rw [smul_one_eq_diagonal,← scalar_apply,← eval_charpoly]
    exact (Polynomial.mem_roots X.charpoly_monic.ne_zero).mp hz
  rw [shift,← neg_sub,det_neg,he,mul_zero]

theorem stable.strict (hs : stable X K) (hk : 0 < K) (he : 0 < ε)
    (hz : z ∈ Crossing.roots (shift X ε)) : z.re < 0 := by
  by_contra! h
  have hu := (hs.inverse hk (show 0 < ((ε:ℂ) + z).re by simpa using add_pos_of_pos_of_nonneg he h)).1
  have hd : (z • (1 : Mat n) - shift X ε).det = 0 := by
    rw [smul_one_eq_diagonal,← scalar_apply,← eval_charpoly]
    exact (Polynomial.mem_roots (shift X ε).charpoly_monic.ne_zero).mp hz
  apply hu
  rw [shift,add_smul,← sub_sub,← neg_sub,det_neg]
  exact mul_eq_zero_of_right _ hd

end Kreiss
end Crossing
