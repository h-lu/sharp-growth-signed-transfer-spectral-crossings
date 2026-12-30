module

public import Proofs.Simple
public import Proofs.FrameSpectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
open Real Adapt Propagation
variable {n m i j : ℕ} {s M L ρ K ε d a b x y δ r : ℝ} {A : Path n} {P : Mesh}

theorem theta_lt (hm : 1 < m) (hs : 0 < s) : theta m s < 1 := by
  have hm' : 0 < (m:ℝ) := by positivity
  rw [theta,ite_eq_right hm.ne']
  exact lt_of_le_of_lt (min_le_left _ _) (by rw [div_lt_one (by positivity)]; linarith)

theorem theta_le (hm : 1 ≤ m) (hs : 0 < s) : theta m s ≤ 1 := by
  rcases hm.eq_or_lt with h|h
  · rw [theta,ite_eq_left h.symm]; exact min_le_right _ _
  · exact (theta_lt h hs).le

theorem eps_le_scale (hm : 1 ≤ m) (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    ε ≤ scale m s ε := by
  simpa only [scale,rpow_one] using rpow_le_rpow_of_exponent_ge he he' (theta_le hm hs)

theorem scale_small (hm : 1 ≤ m) (hs : 0 < s) :
    nearZero fun ε => 0 < ε ∧ ε ≤ scale m s ε ∧ 2 ≤ 1/scale m s ε := by
  apply small_scale (scale_tends hm hs)
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  exact eps_le_scale hm hs he he'.le

theorem rpow_log_zero (hr : 0 < r) :
    Tendsto (fun ε => ε^r * log (1/ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun ε => ε^r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    simpa only [one_mul] using pos_scaled_power hr zero_lt_one
  have hu := (eps_log_tends.comp ht).div_const r
  rw [zero_div] at hu
  apply hu.congr'
  filter_upwards [near_pos] with ε he
  simp only [Function.comp_apply,one_div,log_inv,log_rpow he]
  field_simp

theorem log_small (hm : 1 ≤ m) (hs : 0 < s) :
    nearZero fun ε => m = 1 ∨ ε*log (1/ε) ≤ scale m s ε := by
  rcases hm.eq_or_lt with h|h
  · exact Eventually.of_forall fun _ => Or.inl h.symm
  have ht := rpow_log_zero (sub_pos.mpr (theta_lt h hs))
  unfold nearZero
  filter_upwards [near_pos,ht.eventually_lt_const zero_lt_one] with ε he h'
  right
  have hv := mul_le_mul_of_nonneg_left h'.le (scale_pos m s he).le
  simpa only [scale,← mul_assoc,← rpow_add he,add_sub_cancel,
    add_sub_cancel_right,add_sub_cancel_left,rpow_one,mul_one] using hv

theorem regular.modulus (h : regular s M a b A) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖A x - A y‖ ≤ M*|x-y|^(min s 1) := by
  unfold regular at h
  split at h
  next hs =>
    simpa only [iteratedDerivWithin_zero,min_eq_left hs] using h.2.2 x hx y hy
  next hs =>
    have h' : ∀ z ∈ Icc a b, ‖derivWithin A (Icc a b) z‖ ≤ M := by
      simpa only [iteratedDerivWithin_one] using h.2.1 1 le_rfl
    rw [min_eq_right (le_of_not_ge hs),rpow_one,← Real.norm_eq_abs]
    exact (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
      (h.1.differentiableOn (by simp)) h' hy hx

theorem admissible.good (h : admissible m s M L ρ a b A) (x : ℝ) (hx : x ∈ Icc a b) :
    Good m M ρ (A x) :=
  ⟨h.2.2.1.bound x hx,h.2.2.2 x hx⟩

theorem admissible.size (h : admissible m s M L ρ a b A) (hs : 0 < s)
    (hM : 0 ≤ M) (hp : P.onInterval a b) (hf : P.fine δ) :
    Propagation.size P A (M*δ^(min s 1)) := by
  intro i hi u hu
  apply (h.2.2.1.modulus (hp.cell_sub hi hu) (hp.cut_mem hi.le)).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (sub_nonneg.mpr hu.1)
    ((sub_le_sub hu.2 (le_refl (P.cut i))).trans (hf i hi)) (by positivity)) hM

theorem eps_le_scale_pow (hm : 1 < m) (he : 0 < ε) (he' : ε ≤ 1) (s : ℝ) :
    ε ≤ (scale m s ε)^m := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h : theta m s * (m:ℝ) ≤ 1 := by
    rw [theta,ite_eq_right hm.ne']
    exact (le_div_iff₀ hm').mp (min_le_right _ _)
  rw [scale,← rpow_natCast,← rpow_mul he.le]
  simpa only [rpow_one,mul_comm] using rpow_le_rpow_of_exponent_ge he he' h

theorem scale_balance (hm : 1 < m) (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    (ε/scale m s ε)^s ≤ (scale m s ε)^m := by
  have h : theta m s * ((m:ℝ)+s) ≤ s := by
    rw [theta,ite_eq_right hm.ne']
    exact (le_div_iff₀ (by positivity : 0 < (m:ℝ)+s)).mp (min_le_left _ _)
  have hd := scale_pos m s he
  rw [div_rpow he.le hd.le,div_le_iff₀ (rpow_pos_of_pos hd _),← rpow_natCast,
    ← rpow_add hd,scale,← rpow_mul he.le]
  exact rpow_le_rpow_of_exponent_ge he he' h

theorem scale_of_simple (s ε : ℝ) : scale 1 s ε = ε^(min s 1) := by
  rw [scale,theta,ite_eq_left rfl]

theorem subscale_exists (hs : 0 < s) (M : ℝ) (hr : 0 < r) :
    ∃ δ > (0:ℝ), M*δ^s ≤ r := by
  have ht := (pos_power_tends hs).const_mul M
  rw [mul_zero] at ht
  obtain ⟨δ,hδ,h⟩ := (near_pos.and (ht.eventually_lt_const hr)).exists
  exact ⟨δ,hδ,h.le⟩

end Crossing
