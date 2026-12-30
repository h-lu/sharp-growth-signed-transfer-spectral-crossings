module

public import Proofs.Prefixes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {G : Groups n} {Z L : Mat n}

theorem Groups.lowerUnit.diag (h : G.lowerUnit L) : G.diag L = 1 := by
  ext i j
  rw [Groups.diag, Matrix.of_apply]
  split
  · next h' => exact h i j h'.le
  · next h' => exact (Matrix.one_apply_ne (fun e => h' (congrArg G.group e))).symm

theorem Groups.lower_of_diag (h : G.diag L = L) : G.lower L := by
  intro i j hij
  have he := congrArg (fun D : Mat n => D i j) h.symm
  simpa only [Groups.diag, Matrix.of_apply, ite_eq_right hij.ne] using he

/-- Covariance under an arbitrary nonsingular lower block transformation.
Only the diagonal blocks survive the projection. -/
theorem residual_covariant (hL : G.lower L) (hd : L.det ≠ 0) (hZ : Z.det ≠ 0) :
    residualRows G (L*Z) = G.diag L * residualRows G Z := by
  ext i j
  change ((L*Z) * (1 - priorProjection G (L*Z) (G.group i))) i j = _
  rw [prior_invariant hL hd hZ, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Groups.diag, Matrix.of_apply]
  rcases lt_trichotomy (G.group i) (G.group k) with h|h|h
  · rw [ite_eq_right h.ne, hL i k h, zero_mul, zero_mul]
  · rw [ite_eq_left h, h]
    rfl
  · rw [ite_eq_right h.ne', zero_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_apply, prior_row G hZ k j _ h, sub_self, mul_zero]

theorem residual_det (hG : G.valid) (hZ : Z.det ≠ 0) :
    (residualRows G Z).det = Z.det := by
  have h := (elimination_lower G hZ).det_one hG
  calc
    _ = (residualRows G Z * Z⁻¹ * Z).det :=
      congrArg Matrix.det (Matrix.nonsing_inv_mul_cancel_right Z _ (isUnit_iff_ne_zero.mpr hZ)).symm
    _ = _ := by rw [Matrix.det_mul, h, one_mul]

theorem lowerFactor_spec (hG : G.valid) (hZ : Z.det ≠ 0) :
    G.lowerUnit (lowerFactor G Z) ∧ Z = lowerFactor G Z * residualRows G Z := by
  have hu := isUnit_iff_ne_zero.mpr ((residual_det hG hZ).trans_ne hZ)
  have hinv : lowerFactor G Z = (residualRows G Z * Z⁻¹)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [lowerFactor, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hZ), Matrix.mul_nonsing_inv _ hu]
  exact ⟨hinv.symm ▸ (elimination_lower G hZ).inv hG,
    (Matrix.nonsing_inv_mul_cancel_right _ _ hu).symm⟩

theorem projectRows {n : ℕ} (G : Groups n) (hG : G.valid) (Z : Mat n) (hZ : Z.det ≠ 0) :
    (residualRows G Z).det ≠ 0 ∧
    (∃! L : Mat n, G.lowerUnit L ∧ Z = L * residualRows G Z) ∧
    (∀ L : Mat n, G.lowerUnit L → residualRows G (L*Z) = residualRows G Z) ∧
    (∀ D : Mat n, G.diag D = D → D.det ≠ 0 →
      residualRows G (D*Z) = D * residualRows G Z) := by
  have hd := (residual_det hG hZ).trans_ne hZ
  refine ⟨hd, ⟨lowerFactor G Z, lowerFactor_spec hG hZ, ?_⟩, ?_, ?_⟩
  · intro L hL
    let _ := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hd)
    exact (Matrix.mul_left_injective_of_invertible (residualRows G Z))
      (hL.2.symm.trans (lowerFactor_spec hG hZ).2)
  · intro L hL
    rw [residual_covariant hL.lower ((hL.det_one hG).trans_ne one_ne_zero) hZ, hL.diag, one_mul]
  · intro D hD hd'
    rw [residual_covariant (Groups.lower_of_diag hD) hd' hZ, hD]

end Crossing

