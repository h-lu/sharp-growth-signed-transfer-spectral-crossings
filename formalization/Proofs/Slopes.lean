module

public import Proofs.Orbit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section AC
variable {a b x y c : ℝ} {f : ℝ → ℝ}

theorem ac_comp_on_image {g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ContDiffOn ℝ 1 g (f '' uIcc a b)) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  have hv : Convex ℝ (f '' uIcc a b) := by
    rw [hf.continuousOn.image_uIcc]
    exact convex_Icc _ _
  obtain ⟨K,hK⟩ := hg.exists_lipschitzOnWith one_ne_zero hv
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn)
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hf

theorem ac_slope_lower (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ u ∂volume.restrict (Icc a b), c ≤ deriv f u)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    c * (y-x) ≤ f y - f x := by
  have hs := Icc_subset_Icc hx.1 hy.2
  have hf' := hf.mono (uIcc_subset_uIcc (mem_uIcc_of_le hx.1 hx.2) (mem_uIcc_of_le hy.1 hy.2))
  rw [← hf'.integral_deriv_eq_sub]
  have h := intervalIntegral.integral_mono_ae_restrict hxy
    (intervalIntegrable_const (c := c)) hf'.boundedVariationOn.intervalIntegrable_deriv
    (ae_restrict_of_ae_restrict_of_subset hs hd)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {z : ℝ → E}

/-- A derivative bound imposed only a.e. on a closed subinterval controls all
increments, including those starting or ending on its boundary. -/
theorem ac_dist_bound (hz : AbsolutelyContinuousOnInterval z a b)
    (hd : ∀ᵐ u ∂volume.restrict (Icc a b), ∃ w, HasDerivAt z w u ∧ ‖w‖ ≤ c)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖z y - z x‖ ≤ c * |y-x| := by
  have hab := hx.1.trans hx.2
  have hi : IntervalIntegrable (deriv z) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    refine (integrableOn_const (C := c) (measure_Icc_lt_top (μ := volume)).ne).mono'
      (measurable_deriv z).aestronglyMeasurable ?_
    filter_upwards [hd] with t ht
    obtain ⟨w,hw,h⟩ := ht
    rwa [hw.deriv]
  have hd' : ∀ᵐ u, u ∈ uIcc a b → HasDerivAt z (deriv z u) u := by
    rw [uIcc_of_le hab, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd] with u hu
    obtain ⟨w,hw,-⟩ := hu
    rwa [hw.deriv]
  have hsub : uIcc x y ⊆ Icc a b := by
    rw [← uIcc_of_le hab] at hx hy ⊢
    exact uIcc_subset_uIcc hx hy
  rw [ac_sub_eq_integral hz hi hd'
    (mem_uIcc_of_le hx.1 hx.2) (mem_uIcc_of_le hy.1 hy.2)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  rw [ae_restrict_iff' measurableSet_Icc] at hd
  filter_upwards [hd] with u hu h
  obtain ⟨w,hw,hw'⟩ := hu (hsub (uIoc_subset_uIcc h))
  rwa [hw.deriv]

end AC


section Radial
variable {n : ℕ} {v : Vec n} {M κ ε x : ℝ} {B : Mat n} {z : ℝ → Vec n}

theorem real_inner_coord (v w : Vec n) :
    inner ℝ v w = (∑ i, conj (v i) * w i).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (v i) (w i) = _
  simpa only [RCLike.inner_apply, RCLike.re_to_complex, mul_comm] using
    (real_inner_eq_re_inner ℂ (v i) (w i))

def rayleigh (B : Mat n) (v : Vec n) : ℝ := inner ℝ v (act B v) / ‖v‖ ^ 2

theorem radial.le (h : radial B κ) (hv : v ≠ 0) : κ ≤ rayleigh B v := by
  have hp := norm_pos_iff.mpr hv
  rw [rayleigh, le_div_iff₀ (by positivity), real_inner_coord]
  exact h v

theorem rayleigh_abs (B : Mat n) (hv : v ≠ 0) : |rayleigh B v| ≤ ‖B‖ := by
  have hp := norm_pos_iff.mpr hv
  rw [rayleigh, abs_div, abs_of_nonneg (sq_nonneg ‖v‖), div_le_iff₀ (by positivity)]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_act_le B v) hp.le).trans_eq (by ring))

theorem norm_deriv {w : Vec n} (hd : HasDerivAt z w x) (hz : z x ≠ 0) :
    HasDerivAt (fun u => ‖z u‖) (inner ℝ (z x) w / ‖z x‖) x := by
  have hp := norm_pos_iff.mpr hz
  have h := hd.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  simp only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero' ℝ)] at h
  exact h

theorem log_radius_deriv (he : 0 < ε)
    (hd : HasDerivAt z (ε⁻¹ • act B (z x)) x) (hz : z x ≠ 0) :
    HasDerivAt (fun u => ε * Real.log ‖z u‖) (rayleigh B (z x)) x := by
  have hp := norm_pos_iff.mpr hz
  convert ((norm_deriv hd hz).log hp.ne').const_mul ε using 1
  simp only [rayleigh, real_inner_smul_right]
  field_simp

theorem unit_deriv_bound (he : 0 < ε) (hm : ‖B‖ ≤ M)
    (hd : HasDerivAt z (ε⁻¹ • act B (z x)) x) (hz : z x ≠ 0) :
    ∃ w, HasDerivAt (fun u => unit (z u)) w x ∧ ‖w‖ ≤ 2*M/ε := by
  have hp := norm_pos_iff.mpr hz
  refine ⟨_, ((norm_deriv hd hz).inv hp.ne').smul hd, ?_⟩
  have hdv : ‖ε⁻¹ • act B (z x)‖ ≤ ε⁻¹ * (M * ‖z x‖) := by
    rw [norm_smul_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_act_le B _).trans
      (mul_le_mul_of_nonneg_right hm hp.le)) (by positivity)
  apply (norm_add_le _ _).trans
  simp only [Pi.inv_apply]
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), norm_smul (-_ / ‖z x‖ ^ 2), Real.norm_eq_abs,
    abs_div, abs_neg, abs_div, abs_of_pos hp, abs_of_pos (by positivity : 0 < ‖z x‖ ^ 2)]
  have hinner := (abs_real_inner_le_norm (z x) _).trans (mul_le_mul_of_nonneg_left hdv hp.le)
  calc
    _ ≤ ‖z x‖⁻¹ * (ε⁻¹ * (M * ‖z x‖)) +
        (‖z x‖ * (ε⁻¹ * (M * ‖z x‖)) / ‖z x‖ / ‖z x‖ ^ 2) * ‖z x‖ := by gcongr
    _ = _ := by field_simp; ring

end Radial


section Rates

variable {n : ℕ} {A : Path n} {a b t p κ M ε x y : ℝ} {v : Vec n}

theorem radius_ac (hab : a ≤ b) (hA : IntegrableOn A (Icc a b)) (ht : t ∈ Icc a b)
    (ε : ℝ) (v : Vec n) : AbsolutelyContinuousOnInterval (radius A ε t v) a b :=
  lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (orbit_ac hab hA ht ε v)

theorem radius_nonzero_image (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (ε : ℝ) :
    ∀ u ∈ radius A ε t v '' uIcc a b, u ≠ 0 := by
  rintro _ ⟨z,hz,rfl⟩
  exact (radius_pos hab hA ht (by rwa [uIcc_of_le hab] at hz) hv ε).ne'

theorem level_ac (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (ε : ℝ) :
    AbsolutelyContinuousOnInterval (level A ε t v) a b :=
  (ac_comp_on_image (radius_ac hab hA ht ε v)
    (contDiffOn_id.log (radius_nonzero_image hab hA ht hv ε))).const_mul ε

theorem direction_ac (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (ε : ℝ) :
    AbsolutelyContinuousOnInterval (direction A ε t v) a b :=
  (ac_comp_on_image (radius_ac hab hA ht ε v)
    (contDiffOn_id.inv (radius_nonzero_image hab hA ht hv ε))).smul (orbit_ac hab hA ht ε v)

theorem level_deriv (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (he : 0 < ε) :
    ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt (level A ε t v)
      (rayleigh (A u) (act (U A ε u t) v)) u := by
  filter_upwards [orbit_deriv hab hA ht ε v, ae_restrict_mem measurableSet_Icc] with u hd hu
  exact log_radius_deriv he hd (act_U_ne hab hA ht hu hv ε)

theorem level_bound (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (he : 0 < ε)
    (hm : ∀ u ∈ Icc a b, ‖A u‖ ≤ M) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |level A ε t v y - level A ε t v x| ≤ M * |y-x| := by
  rw [← Real.norm_eq_abs]
  apply ac_dist_bound (level_ac hab hA ht hv ε) _ hx hy
  filter_upwards [level_deriv hab hA ht hv he, ae_restrict_mem measurableSet_Icc] with u hd hu
  exact ⟨_, hd, (rayleigh_abs (A u) (act_U_ne hab hA ht hu hv ε)).trans (hm _ hu)⟩

theorem level_slope (hap : a ≤ p) (hpb : p ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (he : 0 < ε)
    (hrad : ∀ u ∈ Icc p b, radial (A u) κ)
    (hx : x ∈ Icc p b) (hy : y ∈ Icc p b) (hxy : x ≤ y) :
    κ * (y - x) ≤ level A ε t v y - level A ε t v x := by
  have hab := hap.trans hpb
  have hs : uIcc p b ⊆ uIcc a b := by
    rw [uIcc_of_le hpb, uIcc_of_le hab]
    exact Icc_subset_Icc_left hap
  apply ac_slope_lower ((level_ac hab hA ht hv ε).mono hs) _ hx hy hxy
  have hs' : Icc p b ⊆ Icc a b := Icc_subset_Icc_left hap
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs' (level_deriv hab hA ht hv he),
    ae_restrict_mem measurableSet_Icc] with u hd hu
  rw [hd.deriv]
  exact (hrad _ hu).le (act_U_ne hab hA ht (hs' hu) hv ε)

theorem direction_bound (hap : a ≤ p) (hpb : p ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (he : 0 < ε)
    (hm : ∀ u ∈ Icc p b, ‖A u‖ ≤ M)
    (hx : x ∈ Icc p b) (hy : y ∈ Icc p b) :
    ‖direction A ε t v y - direction A ε t v x‖ ≤ (2*M/ε) * |y-x| := by
  have hab := hap.trans hpb
  have hs : uIcc p b ⊆ uIcc a b := by
    rw [uIcc_of_le hpb, uIcc_of_le hab]
    exact Icc_subset_Icc_left hap
  apply ac_dist_bound ((direction_ac hab hA ht hv ε).mono hs) _ hx hy
  have hs' : Icc p b ⊆ Icc a b := Icc_subset_Icc_left hap
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs' (orbit_deriv hab hA ht ε v),
    ae_restrict_mem measurableSet_Icc] with u hd hu
  exact unit_deriv_bound he (hm _ hu) hd (act_U_ne hab hA ht (hs' hu) hv ε)

end Rates
end Crossing

