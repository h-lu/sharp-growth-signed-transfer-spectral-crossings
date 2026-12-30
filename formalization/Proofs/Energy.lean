module

public import Proofs.Dissipation
public import Proofs.Slopes
public import Proofs.Backward

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Real
variable {a b ε : ℝ} {g : ℝ → ℝ}

theorem energy_estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : ℝ → E} (hab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ w : E, HasDerivAt v w x ∧
      inner ℝ (v x) w ≤ g x * ‖v x‖^2) :
    ‖v b‖ ≤ exp (∫ x in a..b, g x) * ‖v a‖ := by
  let F := fun x => ∫ t in a..x, g t
  let f := fun x => exp (-2 * F x) * ‖v x‖^2
  have hF := primitive_ac hg left_mem_uIcc
  have hf : AbsolutelyContinuousOnInterval f a b :=
    (smooth_ac_comp (f := fun x => exp (-2*x)) (by fun_prop) hF).fun_mul
      (ac_smooth (g := fun y => ‖y‖^2) (contDiff_id.norm_sq ℝ) hv)
  have h₁ : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt F (g x) x := by
    rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hab]
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx h
    exact hx h a left_mem_uIcc
  have h₂ : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ deriv (-f) x := by
    filter_upwards [hd,h₁] with x hx h
    obtain ⟨w,hw,hb⟩ := hx
    have hn := (((h.const_mul (-2)).exp.mul hw.norm_sq).neg).deriv
    change deriv (-f) x = _ at hn
    rw [hn]
    linarith [mul_le_mul_of_nonneg_left hb (exp_pos (-2 * F x)).le]
  have h := ac_slope_lower hf.neg h₂ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [zero_mul,Pi.neg_apply,Pi.neg_apply,sub_nonneg,neg_le_neg_iff] at h
  have h0 : F a = 0 := intervalIntegral.integral_same
  change exp (-2 * F b) * ‖v b‖^2 ≤ exp (-2 * F a) * ‖v a‖^2 at h
  rw [h0,mul_zero,exp_zero,one_mul,neg_mul,exp_neg,← div_eq_inv_mul,
    div_le_iff₀ (exp_pos _)] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, pow_two (exp _), ← exp_add, ← two_mul,mul_comm (exp _)]
  exact h

variable {n j : ℕ} {Y : Path n}

theorem wedge_left_deriv {A : Mat n} {x : ℝ}
    (h : HasDerivAt Y (A * Y x) x) (j : ℕ) :
    HasDerivAt (fun t => wedge j (Y t)) (additive j A * wedge j (Y x)) x := by
  have hd := deriv_wedge_path j (c := 1) (V := A * Y x) (by rw [one_smul]; exact h)
  rwa [one_smul, fderiv_wedge_mul] at hd

theorem volume_energy (hab : a ≤ b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ A : Mat n,
      HasDerivAt Y (A * Y x) x ∧ Dissipates j A (g x)) :
    vol j (Y b) ≤ exp (∫ x in a..b, g x) * vol j (Y a) := by
  rw [vol,Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
  intro v
  rw [mul_assoc]
  have hw : AbsolutelyContinuousOnInterval (fun x => wedge j (Y x)) a b :=
    ac_smooth ((wedge_smooth n j).restrict_scalars ℝ) hY
  have hv := (applyVector v).lipschitzWith.comp_absolutelyContinuousOnInterval hw
  apply le_trans (energy_estimate hab hv hg ?_) (mul_le_mul_of_nonneg_left
    (norm_act_le (wedge j (Y a)) v) (exp_pos _).le)
  filter_upwards [hd] with x hx
  obtain ⟨A,hA,hb⟩ := hx
  refine ⟨_,(applyVector v).hasFDerivAt.comp_hasDerivAt x (wedge_left_deriv hA j),?_⟩
  change inner ℝ (act (wedge j (Y x)) v) (act (additive j A * wedge j (Y x)) v) ≤ _
  rw [act_mul]
  exact hb _


theorem transformed_energy {P A : Path n} (hab : a ≤ b) (hY : Evolves A ε a b Y)
    (hP : AbsolutelyContinuousOnInterval P a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ D : Mat n,
      HasDerivAt P D x ∧ (P x).det ≠ 0 ∧
        Dissipates j (D * (P x)⁻¹ + ε⁻¹ • (P x * A x * (P x)⁻¹)) (g x)) :
    vol j (P b * Y b) ≤ exp (∫ x in a..b, g x) * vol j (P a * Y a) := by
  apply volume_energy hab (ac_mul hP hY.1) hg
  filter_upwards [hd,hY.2] with x hx hy
  obtain ⟨D,hD,hi,he⟩ := hx
  refine ⟨_,?_,he⟩
  convert hD.mul hy using 1
  rw [add_mul,smul_mul_assoc,mul_smul_comm]
  simp only [← mul_assoc]
  simp only [mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hi),one_mul]

theorem index_nonempty (hj : j ≤ n) : Nonempty (Index n j) := ⟨Fin.castLEOrderEmb hj⟩

theorem vol_mul_le (A B : Mat n) (j : ℕ) : vol j (A * B) ≤ vol j A * vol j B := by
  rw [vol,wedge_mul]
  exact norm_mul_le _ _

theorem vol_unit (hj : j ≤ n) : vol j (1 : Mat n) = 1 := by
  have := index_nonempty hj
  rw [vol,wedge_one,norm_one]

theorem evolves_energy {A : Path n} (hab : a ≤ b) (hY : Evolves A ε a b Y) (he : 0 < ε)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), Dissipates j (A x) (g x)) :
    vol j (Y b) ≤ exp ((∫ x in a..b, g x)/ε) * vol j (Y a) := by
  rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  apply volume_energy hab hY.1 (hg.const_mul _)
  filter_upwards [hY.2,hd] with x hx h
  exact ⟨_,by rw [smul_mul_assoc]; exact hx,h.smul (inv_nonneg.mpr he.le)⟩

theorem volume_U_le {A : Path n} (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (he : 0 < ε) (hj : j ≤ n) :
    vol j (U A ε b a) ≤ exp (compoundCost n * (∫ x in a..b, ‖A x‖)/ε) := by
  have h := evolves_energy hab (evolves_U hab hA left_mem_uIcc ε) he
    (hA.norm.const_mul (compoundCost n)) (Eventually.of_forall fun x => dissipates_norm (A x) hj)
  rwa [intervalIntegral.integral_const_mul, Volterra.U_self hA left_mem_uIcc,vol_unit hj,mul_one] at h

theorem volume_reverse_le {A : Path n} (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (he : 0 < ε) (hj : j ≤ n) :
    vol j (U A ε a b) ≤ exp (compoundCost n * (∫ x in a..b, ‖A x‖)/ε) := by
  rw [← backward_eq hab hA left_mem_uIcc right_mem_uIcc, backward, Matrix.star_eq_conjTranspose,
    vol,wedge_star, Matrix.l2_opNorm_conjTranspose]
  simpa only [vol,dual,norm_neg,norm_star] using volume_U_le hab (dual_int hA) he hj

end Crossing
