module

public import Proofs.Coordinates
public import Proofs.Dissipation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ} {u : Fin n → ℂ} {A B Y S : Mat n} {η K : ℝ}

theorem diag_resolvent {z : ℂ} (hη : 0 < η) (ha : away (Matrix.diagonal u) z η) :
    ‖resolvent (Matrix.diagonal u) z‖ ≤ η⁻¹ := by
  have hi : ∀ i, η ≤ ‖z-u i‖ := fun i => ha _ ((labels_diagonal u).mem i)
  have hh : resolvent (Matrix.diagonal u) z = Matrix.diagonal (fun i => (z-u i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_one_eq_diagonal,Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal]
    have hd : (fun k => (z-u k)*(z-u k)⁻¹) = (fun _ => (1:ℂ)) :=
      funext fun k => mul_inv_cancel₀ (norm_pos_iff.mp (hη.trans_le (hi k)))
    rw [hd,Matrix.diagonal_one]
  rw [hh,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hη.le)).mpr
  intro i
  rw [norm_inv]
  exact inv_anti₀ hη (hi i)

def matchFactor (n : ℕ) := 4*((n*n:ℕ):ℝ)

theorem matchFactor_nonneg (n : ℕ) : 0 ≤ matchFactor n := by unfold matchFactor; positivity

theorem near_normal_pair (hη : 0 < η) (hd : ‖Y - Matrix.diagonal u‖ ≤ η) :
    paired (Matrix.diagonal u) Y (matchFactor n * η) := by
  let D := Matrix.diagonal u
  let Q := fun t : ℝ => D + t • (Y-D)
  have hc : Continuous Q := by unfold Q; fun_prop
  rw [show matchFactor n * η = 2*(2*η)*(n*n:ℕ) by unfold matchFactor; ring]
  apply pair_along Q hc.continuousOn (by simp [D,Q]) (by simp [Q]) (by positivity)
  intro t ht z hz
  by_contra! ha
  have hq : ‖Q t - D‖ ≤ η := by
    rw [show Q t - D = t • (Y-D) by simp [Q], norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hd
  apply exclude_perturbed_root (by positivity : 0 < 2*η) ha _ hz
  have h := mul_le_mul (diag_resolvent (by positivity) ha) hq (norm_nonneg _) (by positivity)
  apply h.trans_lt
  rw [← div_eq_inv_mul,div_lt_one (by positivity)]
  linarith

theorem similarity_roots (A : Mat n) (hS : S.det ≠ 0) : roots (S * A * S⁻¹) = roots A := by
  rw [roots,Matrix.charpoly_mul_comm,← mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hS),one_mul,roots]

theorem similarity_pair (hη : 0 < η) (hS : S.det ≠ 0)
    (hd : ‖S * B * S⁻¹ - Matrix.diagonal u‖ ≤ η) :
    paired (Matrix.diagonal u) B (matchFactor n * η) := by
  have h := near_normal_pair hη hd
  unfold paired at h
  rwa [similarity_roots _ hS] at h

theorem similar_close (hS : S.det ≠ 0) (A B : Mat n) :
    ‖S * A * S⁻¹ - B‖ ≤ ‖B * S - S * A‖ * ‖S⁻¹‖ := by
  rw [norm_sub_rev]
  have h := norm_mul_le (B*S - S*A) S⁻¹
  rwa [sub_mul, mul_assoc B S, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS),mul_one] at h

end Crossing
