module

public import Crossing.Blocks
public import Proofs.Backward

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {a b ε t : ℝ}

theorem ae_interior : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

/-- Finite-dimensional absolutely continuous curves have an L¹ velocity.
The interval endpoints play no role in the a.e. identity. -/
theorem ac_velocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    IntegrableOn (derivWithin f (Icc a b)) (Icc a b) ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f (derivWithin f (Icc a b) x) x := by
  let ι := Fin (Module.finrank ℝ E)
  let T : E ≃L[ℝ] ι → ℝ := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let y := T ∘ f
  let g := fun x i => deriv (fun t => y t i) x
  have hac (i : ι) : AbsolutelyContinuousOnInterval (fun t => y t i) a b :=
    ((ContinuousLinearMap.proj i).comp T.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hg : IntegrableOn g (Icc a b) :=
    integrable_pi_iff.mpr fun i => (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hac i).intervalIntegrable_deriv
  have hd : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ i, HasDerivAt (fun t => y t i) (g x i) x := by
    rw [ae_all_iff]
    intro i
    rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hab]
    filter_upwards [(hac i).ae_differentiableAt] with x hx h
    exact (hx h).hasDerivAt
  have hD : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f (T.symm (g x)) x ∧
      T.symm (g x) = derivWithin f (Icc a b) x := by
    filter_upwards [hd, ae_interior] with x hx hi
    have hh : HasDerivAt y (g x) x := hasDerivAt_pi.mpr hx
    have h : HasDerivAt f (T.symm (g x)) x := by
      simpa only [Function.comp_def, y, ContinuousLinearEquiv.coe_coe, T.symm_apply_apply] using
        (T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hh)
    exact ⟨h,by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2), h.deriv]⟩
  refine ⟨(T.symm.toContinuousLinearMap.integrableOn_comp hg).congr
    (hD.mono fun _ h => h.2), ?_⟩
  filter_upwards [hD] with x hx
  rw [← hx.2]
  exact hx.1

variable {n : ℕ} {A P : Path n}

theorem continuous_inverse (hP : ContinuousOn P (Icc a b))
    (hinv : ∀ x ∈ Icc a b, (P x).det ≠ 0) :
    ContinuousOn (fun x => (P x)⁻¹) (Icc a b) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  have hd : ContinuousOn (fun x => (P x).det) (Icc a b) :=
    (continuous_id' (X := Mat n)).matrix_det.comp_continuousOn hP
  have ha : ContinuousOn (fun x => (P x).adjugate) (Icc a b) :=
    (continuous_id' (X := Mat n)).matrix_adjugate.comp_continuousOn hP
  exact (hd.inv₀ hinv).smul ha


def moving (A P : Path n) (a b ε : ℝ) : Path n :=
  fun x => conjugated A P x - ε • connection P a b x

theorem moving_int (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (hP : AbsolutelyContinuousOnInterval P a b) (hinv : ∀ x ∈ Icc a b, (P x).det ≠ 0)
    (ε : ℝ) : IntegrableOn (moving A P a b ε) (Icc a b) := by
  have hp := hP.continuousOn
  rw [uIcc_of_le hab] at hp
  have hi := continuous_inverse hp hinv
  have hc := (IntegrableOn.continuousOn_mul hi hA isCompact_Icc).mul_continuousOn hp isCompact_Icc
  have hd := IntegrableOn.continuousOn_mul hi (ac_velocity hab hP).1 isCompact_Icc
  exact hc.sub (Integrable.smul ε hd)

theorem moving_deriv (x : ℝ) (he : 0 < ε) (hi : (P x).det ≠ 0)
    {Y : Path n} (hY : HasDerivAt Y (ε⁻¹ • (moving A P a b ε x * Y x)) x)
    (hP : HasDerivAt P (diffAt P a b x) x) :
    HasDerivAt (fun u => P u * Y u) (ε⁻¹ • (A x * (P x * Y x))) x := by
  convert hP.mul hY using 1
  have hh : P x * moving A P a b ε x = A x * P x - ε • diffAt P a b x := by
    rw [moving, conjugated, connection, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), one_mul, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), one_mul]
  rw [mul_smul_comm, ← mul_assoc (P x), hh, sub_mul, smul_mul_assoc, smul_sub,
    inv_smul_smul₀ he.ne', add_sub_cancel, mul_assoc]

theorem moving_solves (hab : a ≤ b) (he : 0 < ε)
    (hP : AbsolutelyContinuousOnInterval P a b)
    (hinv : ∀ x ∈ Icc a b, (P x).det ≠ 0)
    {Y : Path n} (hY : Evolves (moving A P a b ε) ε a b Y) (Z : Mat n) :
    Evolves A ε a b (fun x => P x * Y x * Z) := by
  refine ⟨ac_smooth (g := fun X => X * Z) (contDiff_id.mul contDiff_const)
    (ac_mul hP hY.1), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,(ac_velocity hab hP).2,hY.2] with x hx hp hy
  simpa only [smul_mul_assoc, mul_assoc] using (moving_deriv x he (hinv x hx) hy hp).mul_const Z


namespace Support

theorem frameChange {n : ℕ} (A P : Path n) (a b ε : ℝ) (hab : a ≤ b)
    (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) (hP : AbsolutelyContinuousOnInterval P a b)
    (hinv : ∀ x ∈ Icc a b, (P x).det ≠ 0) :
    let D := fun x => conjugated A P x - ε • connection P a b x
    IntegrableOn D (Icc a b) ∧ intervalPairs a b fun x t =>
      U A ε x t = P x * U D ε x t * (P t)⁻¹ ∧
      ∀ Z : Mat n, ‖P x * Z * (P t)⁻¹ - U A ε x t‖ ≤
        ‖P x‖ * ‖(P t)⁻¹‖ * ‖Z - U D ε x t‖ := by
  let D := moving A P a b ε
  have hd := moving_int hab hA hP hinv ε
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hd
  refine ⟨hd,?_⟩
  intro t ht x hx
  have ht' : t ∈ uIcc a b := (uIcc_of_le hab).symm ▸ ht
  have hx' : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.trans hx.1,hx.2⟩
  have h := moving_solves hab he hP hinv (evolves_U hab h₂ ht' ε) (P t)⁻¹
  have h0 : U A ε t t = P t * U D ε t t * (P t)⁻¹ := by
    rw [Volterra.U_self h₁ ht', Volterra.U_self h₂ ht', mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hinv t ht))]
  have heq := (evolves_U hab h₁ ht' ε).unique h hab h₁ ht' h0 hx'
  refine ⟨heq,?_⟩
  intro Z
  dsimp only at heq
  rw [heq, ← sub_mul, ← mul_sub]
  apply (norm_mul_le _ _).trans
  exact (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq
    (mul_right_comm _ _ _)

end Support
end Crossing
