module

public import Proofs.ShearProfile

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Shear
open Examples Real
variable {u r ε x a b c : ℝ} {A : Path 2}

def weight (z : ℝ) : ℝ := ‖tri z 1 1‖

theorem weight_ge (z : ℝ) : 1 ≤ weight z ∧ z ≤ weight z := by
  have h := tri_le_first z 1 1
  have hh : 0 ≤ ‖tri z 1 1‖ := norm_nonneg _
  unfold weight
  constructor <;> nlinarith

theorem weight_pos (z : ℝ) : 0 < weight z := zero_lt_one.trans_le (weight_ge z).1

theorem weight_small (hz : a ≤ 1) (hz' : 0 ≤ a) : weight a ≤ 2 := by
  have h := tri_bound a 1 1
  rw [abs_of_nonneg hz',abs_one,max_eq_right hz] at h
  exact h.trans_eq (by norm_num)

theorem weight_large (hz : 1 ≤ a) : weight a ≤ a*2 := by
  have h := tri_bound a 1 1
  rw [abs_of_nonneg (zero_le_one.trans hz),abs_one,max_eq_left hz] at h
  exact h.trans (by linarith)

theorem log_weight_small (hx : x ≤ r) (he : 0 < ε) :
    log (weight (ratio r ε x)) ∈ Icc (0:ℝ) 1 := by
  have h : ratio r ε x ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) he.le)
  exact ⟨log_nonneg (weight_ge _).1,(log_le_sub_one_of_pos (weight_pos _)).trans
    (by linarith [weight_small h ratio_pos.le])⟩

theorem log_weight_large (hx : r ≤ x) (he : 0 < ε) :
    log (weight (ratio r ε x)) - (x-r)/ε ∈ Icc (0:ℝ) 1 := by
  have h : 1 ≤ ratio r ε x := one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr hx) he.le)
  have h1 := log_le_log (ratio_pos (r := r) (x := x) (ε := ε)) (weight_ge _).2
  have h2 := log_le_log (weight_pos _) (weight_large h)
  rw [log_mul ratio_pos.ne' (by norm_num)] at h2
  simp only [ratio,log_exp] at h1 h2 ⊢
  exact ⟨by linarith,by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]⟩

theorem shear_norm (u r ε x : ℝ) : ‖shear u r ε x true‖ =
    slow u ε x * weight (ratio r ε x) := by
  have hh : shear u r ε x true = slow u ε x • tri (ratio r ε x) 1 1 := by
    rw [true_eq,tri_smul,slow_ratio,mul_one]
  rw [hh,norm_smul,Real.norm_of_nonneg slow_pos.le]
  rfl

theorem shear_prefix (u r ε x : ℝ) :
    prefixVolume (shear u r ε x true) {0} = fast u r ε x := by
  rw [true_eq,single_volume,Fin.sum_univ_two]
  change √‖((fast u r ε x):ℂ) * conj (fast u r ε x : ℂ) + (0:ℂ) * conj 0‖ = _
  simp [abs_of_pos fast_pos, ← pow_two, Real.sqrt_sq fast_pos.le]

theorem experiment_largest (h : shearPath A u r ε) (he : 0 < ε) :
    let T := experiment A ε
    T.loss .largest (actualCap T) 0 =
      1 + ε * (log (weight (ratio r ε 0)) - log (weight (ratio r ε 1))) := by
  change S A ((twoGroups 2).q 0) 1 0 + ε *
    log (vol ((twoGroups 2).q 0) ((experiment A ε).Ux 0) /
      vol ((twoGroups 2).q 0) ((experiment A ε).Ux 1)) = _
  rw [q_eq,experiment_S h,vol_first,vol_first,experiment_U h (left_mem_Icc.mpr zero_le_one),
    experiment_U h (right_mem_Icc.mpr zero_le_one),shear_norm,shear_norm,
    log_div (mul_pos slow_pos (weight_pos _)).ne' (mul_pos slow_pos (weight_pos _)).ne',
    log_mul slow_pos.ne' (weight_pos _).ne',log_mul slow_pos.ne' (weight_pos _).ne',
    slow,slow,log_exp,log_exp]
  field_simp
  ring

theorem experiment_selected (h : shearPath A u r ε) (he : 0 < ε) :
    let T := experiment A ε
    T.loss .selected (actualCap T) 0 = r + ε * log (weight (ratio r ε 0)) := by
  change S A ((twoGroups 2).q 0) 1 0 + ε *
    log (vol ((twoGroups 2).q 0) ((experiment A ε).Ux 0) /
      prefixVolume ((1 : Mat 2)⁻¹ * (experiment A ε).Ux 1) ((twoGroups 2).headRows 0)) = _
  rw [q_eq,head_eq,inv_one,one_mul,experiment_S h,vol_first,
    experiment_U h (left_mem_Icc.mpr zero_le_one),
    experiment_U h (right_mem_Icc.mpr zero_le_one),shear_norm,shear_prefix,
    log_div (mul_pos slow_pos (weight_pos _)).ne' fast_pos.ne',
    log_mul slow_pos.ne' (weight_pos _).ne',slow,fast,log_exp,log_exp]
  field_simp
  ring


theorem largest_error (h : shearPath A u r ε) (he : 0 < ε) (hr : r ∈ Icc (0:ℝ) 1) :
    let T := experiment A ε
    |T.loss .largest (actualCap T) 0 - r| ≤ ε := by
  have h1 := log_weight_small hr.1 he
  have h2 := log_weight_large hr.2 he
  have hd : |log (weight (ratio r ε 0)) - (log (weight (ratio r ε 1)) - (1-r)/ε)| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [h1.2,h2.1],by linarith [h2.2,h1.1]⟩
  have hm := mul_le_mul_of_nonneg_left hd he.le
  rw [mul_one, ← abs_of_pos he, ← abs_mul, abs_of_pos he] at hm
  dsimp only
  rw [experiment_largest h he]
  convert hm using 2
  field_simp
  ring

theorem q_value (h : shearPath A u r ε) (_he : 0 < ε) (hx : x ∈ Icc (0:ℝ) 1)
    {g : Gauge} (hl : 0 ≤ (experiment A ε).loss g (actualCap (experiment A ε)) 0) :
    let T := experiment A ε
    T.Q g (actualCap T) x = exp ((T.loss g (actualCap T) 0 - x)/ε) := by
  dsimp only
  rw [experiment_Q,max_eq_left hl,experiment_chi h hx,← exp_add,← add_div,sub_eq_add_neg]

theorem q_selected_log (h : shearPath A u r ε) (he : 0 < ε) (hx : x ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) :
    let T := experiment A ε
    ε * log (T.Q .selected (actualCap T) x) = r-x + ε * log (weight (ratio r ε 0)) := by
  have hl : 0 ≤ (experiment A ε).loss .selected (actualCap (experiment A ε)) 0 := by
    rw [experiment_selected h he]
    exact add_nonneg hr (mul_nonneg he.le (log_weight_small hr he).1)
  dsimp only
  rw [q_value h he hx hl,log_exp,mul_div_cancel₀ _ he.ne',experiment_selected h he]
  ring

theorem q_largest_ratio (h : shearPath A u r ε) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 1 ≤ r) :
    let T := experiment A ε
    T.Q .largest (actualCap T) 1 = weight (ratio r ε 0) / weight (ratio r ε 1) := by
  have hl : 0 ≤ (experiment A ε).loss .largest (actualCap (experiment A ε)) 0 := by
    rw [experiment_largest h he.1]
    have ht := (log_weight_small hr he.1).2
    have hb := (log_weight_small (zero_le_one.trans hr) he.1).1
    nlinarith [he.1,he.2]
  dsimp only
  rw [q_value h he.1 (right_mem_Icc.mpr zero_le_one) hl,experiment_largest h he.1,
    add_sub_cancel_left,mul_div_cancel_left₀ _ he.1.ne',exp_sub, exp_log (weight_pos _),
    exp_log (weight_pos _)]

theorem neg_exp_tends (ha : a < 0) :
    Tendsto (fun ε : ℝ => exp (a/ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [Function.comp_def,div_eq_mul_inv] using
    tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg ha)

theorem q_tends (hr : 1 < r) :
    Tendsto (fun ε => weight (ratio r ε 0) / weight (ratio r ε 1)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hw : Continuous weight := by
    have h : ContDiff ℝ 1 (fun x : ℝ => tri x 1 1) :=
      tri_smooth contDiff_id contDiff_const contDiff_const
    exact h.continuous.norm
  have h1 := (hw.tendsto 0).comp (neg_exp_tends (show 0-r < 0 by linarith))
  have h2 := (hw.tendsto 0).comp (neg_exp_tends (show 1-r < 0 by linarith))
  have h3 := h1.div h2 (weight_pos _).ne'
  rwa [div_self (weight_pos _).ne'] at h3

end Shear
end Crossing
