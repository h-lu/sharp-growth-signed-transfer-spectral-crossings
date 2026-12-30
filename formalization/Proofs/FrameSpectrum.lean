module

public import Crossing.Connection
public import Proofs.Resolvent
public import Proofs.Frame
public import Proofs.Relative

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m : ℕ} {s M L ρ F r C : ℝ}

theorem pos_power_tends (hr : 0 < r) :
    Tendsto (fun ε : ℝ => ε^r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Real.zero_rpow hr.ne'] using
    (((Real.continuous_rpow_const hr.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))

theorem pos_scaled_power (hr : 0 < r) (hC : 0 < C) :
    Tendsto (fun ε : ℝ => C * ε^r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero] using (pos_power_tends hr).const_mul C
  · exact near_pos.mono fun ε he => mul_pos hC (Real.rpow_pos_of_pos he _)

theorem pairing_linear (n m : ℕ) (M ρ K : ℝ) (hm : m ∈ Icc 1 n) (hr : 0 < ρ) (hk : 0 ≤ K) :
    ∃ C > (0 : ℝ), nearZero fun ε => ∀ B : Mat n, ‖B‖ ≤ M → diskCap m ρ B →
      ∀ Y : Mat n, ‖Y-B‖ ≤ ε*K → paired B Y (C*ε^(1/(m : ℝ))) := by
  obtain ⟨_,c,_,hc,hp⟩ := Support.resolventPairing n m M ρ hm hr
  let C := ((K+1)/c)^(1/(m:ℝ))
  have hC : 0 < C := by unfold C; positivity
  have hm' : 0 < m := hm.1
  refine ⟨C,hC,?_⟩
  have ht := pos_scaled_power (show 0 < 1/(m:ℝ) by positivity) hC
  unfold nearZero
  filter_upwards [near_pos,ht.eventually hp] with ε he h
  intro B hB hcap Y hY
  apply (h B hB hcap).2 Y
  apply hY.trans
  unfold C
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) hm'.ne',
    Real.rpow_inv_natCast_pow he.le hm'.ne', ← mul_assoc, mul_div_cancel₀ _ hc.ne']
  nlinarith

theorem moving_charpoly (A P : Path n) (a b ε x : ℝ) (hi : (P x).det ≠ 0) :
    (moving A P a b ε x).charpoly =
      (A x - ε • (diffAt P a b x * (P x)⁻¹)).charpoly := by
  have hd : moving A P a b ε x = (P x)⁻¹ * (A x * P x - ε • diffAt P a b x) := by
    rw [moving, conjugated, connection, mul_sub, mul_smul_comm, mul_assoc]
  rw [hd, Matrix.charpoly_mul_comm, sub_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), mul_one, smul_mul_assoc]

namespace Support

theorem frameSpectrum (n m : ℕ) (s M L ρ F : ℝ) (h : parameters n m s M L ρ) :
    ∃ C > (0 : ℝ), nearZero fun ε => ∀ (a b : ℝ) (A P : Path n),
      admissible m s M L ρ a b A → ContDiffOn ℝ 1 P (Icc a b) →
      (∀ x ∈ Icc a b, invBound (P x) F ∧ ‖diffAt P a b x‖ ≤ F) →
      ∀ x ∈ Icc a b,
        paired (A x) (conjugated A P x - ε • connection P a b x) (C*ε^(1/(m : ℝ))) := by
  obtain ⟨C,hC,hp⟩ := pairing_linear n m M ρ (F^2) ⟨h.1,h.2.1⟩ h.bounds.2.2 (sq_nonneg _)
  refine ⟨C,hC,?_⟩
  unfold nearZero
  filter_upwards [near_pos,hp] with ε he hh
  intro a b A P hA _ hP x hx
  obtain ⟨⟨hi,hf,hf'⟩,hd⟩ := hP x hx
  let Y := A x - ε • (diffAt P a b x * (P x)⁻¹)
  have hY : ‖Y - A x‖ ≤ ε*F^2 := by
    rw [show Y - A x = -(ε • (diffAt P a b x * (P x)⁻¹)) by unfold Y; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg he.le, pow_two]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hd hf' (norm_nonneg _) ((norm_nonneg _).trans hf))) he.le
  obtain ⟨u,v,hu,hv,hw⟩ := hh (A x) (hA.2.2.1.bound x hx) (hA.2.2.2 x hx) Y hY
  refine ⟨u,v,hu,?_,hw⟩
  change _ = (moving A P a b ε x).charpoly.roots
  rw [moving_charpoly A P a b ε x hi]
  exact hv

end Support
end Crossing
