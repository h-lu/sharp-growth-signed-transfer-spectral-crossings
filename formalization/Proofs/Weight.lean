module

public import Proofs.Power

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Variation
open Real
variable {k : ℕ} {s M L a b d r x y z u v C D : ℝ}
  {f g w : ℝ → ℝ}

def factor (k : ℕ) (s d : ℝ) : ℝ := 1 + d^((k:ℝ)-1-k/s)
def weight (k : ℕ) (d x : ℝ) : ℝ := 1 / (d + |x|^(1/(k:ℝ)))
def area (s x : ℝ) : ℝ := x + s*x^(1/s)

theorem factor_one (k : ℕ) (s : ℝ) (hd : 0 < d) : 1 ≤ factor k s d :=
  le_add_of_nonneg_right (by positivity)
theorem factor_pos (k : ℕ) (s : ℝ) (hd : 0 < d) : 0 < factor k s d :=
  zero_lt_one.trans_le (factor_one k s hd)
theorem weight_pos (k : ℕ) (hd : 0 < d) (x : ℝ) : 0 < weight k d x := by
  unfold weight
  positivity
theorem weight_cont (k : ℕ) (hd : 0 < d) : Continuous (weight k d) :=
  continuous_const.div (continuous_const.add
    ((continuous_id'.abs).rpow_const fun x => Or.inr (by positivity))) (fun x => by positivity)

theorem ratio (hs : 1 < s) (hd : 0 < d) (hy : 0 < y) (hy' : y ≤ 1) (k : ℕ) :
    y^((k:ℝ)*(1-1/s))/(d+y) ≤ factor k s d := by
  let r := (k:ℝ)*(1-1/s)
  have hs' := zero_lt_one.trans hs
  have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr ((div_le_one hs').mpr hs.le))
  have he : factor k s d = 1 + d^(r-1) := by
    rw [factor,show (k:ℝ)-1-k/s = r-1 by unfold r; ring]
  rw [he]
  rcases le_total y d with h|h
  · apply le_add_of_nonneg_of_le zero_le_one
    rw [rpow_sub_one hd.ne']
    exact div_le_div₀ (by positivity) (rpow_le_rpow hy.le h hr) hd
      (le_add_of_nonneg_right hy.le)
  · have hx : y^r/(d+y) ≤ y^(r-1) := by
      rw [rpow_sub_one hy.ne']
      exact div_le_div_of_nonneg_left (by positivity) hy (le_add_of_nonneg_left hd.le)
    apply hx.trans
    rcases le_total r 1 with h'|h'
    · exact le_add_of_nonneg_of_le zero_le_one (rpow_le_rpow_of_nonpos hd h (sub_nonpos.mpr h'))
    · exact le_add_of_le_of_nonneg (rpow_le_one hy.le hy' (sub_nonneg.mpr h')) (by positivity)

theorem weight_upper (hk : 0 < k) (hs : 1 < s) (hd : 0 < d) (hx : 0 < x) :
    weight k d x ≤ factor k s d * (1 + x^(1/s-1)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hy := rpow_pos_of_pos hx (1/(k:ℝ))
  rw [weight,abs_of_pos hx]
  rcases le_total x 1 with h|h
  · have ht := ratio hs hd hy (rpow_le_one hx.le h (by positivity)) k
    have he : (x^(1/(k:ℝ)))^((k:ℝ)*(1-1/s)) = x^(1-1/s) := by
      rw [← rpow_mul hx.le, show 1/(k:ℝ)*((k:ℝ)*(1-1/s)) = 1-1/s by field_simp]
    rw [he, ← mul_one_div] at ht
    have hu := (le_div_iff₀' (rpow_pos_of_pos hx (1-1/s))).mpr ht
    apply hu.trans
    rw [div_eq_mul_inv,← rpow_neg hx.le,neg_sub]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (factor_pos _ _ hd).le
  · apply (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_of_le hd.le (one_le_rpow h (by positivity))) |>.trans
    exact one_le_mul_of_one_le_of_one_le (factor_one k s hd) (le_add_of_nonneg_right (by positivity))


theorem area_mono (hs : 0 < s) (hx : 0 ≤ x) (hy : x ≤ y) : area s x ≤ area s y :=
  add_le_add hy (mul_le_mul_of_nonneg_left (rpow_le_rpow hx hy (by positivity)) hs.le)

theorem area_nonneg (hs : 0 < s) (hx : 0 ≤ x) : 0 ≤ area s x := by
  unfold area
  positivity

theorem weight_pos_interval (hk : 0 < k) (hs : 1 < s) (hd : 0 < d)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ z in u..v, weight k d z) ≤ factor k s d * area s (v-u) := by
  have hs' := zero_lt_one.trans hs
  have h := sub_nonneg.mpr huv
  have ht : -1 < 1/s-1 := by linarith [one_div_pos.mpr hs']
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v-u) ht
  have hc : IntervalIntegrable (fun z => weight k d (u+z)) volume 0 (v-u) := ((weight_cont k hd).comp (continuous_const.add continuous_id')).intervalIntegrable
    (μ := volume) 0 (v-u)
  have he : (∫ z in 0..v-u, weight k d (u+z)) = (∫ z in u..v, weight k d z) := by
    rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]
  rw [← he]
  apply (intervalIntegral.integral_mono_on_of_le_Ioo h hc
    ((intervalIntegrable_const (c := (1:ℝ)) |>.add hi).const_mul (factor k s d)) ?_).trans_eq
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,integral_rpow (Or.inl ht),
      sub_add_cancel,zero_rpow (one_div_pos.mpr hs').ne',sub_zero,div_div_eq_mul_div,div_one,mul_comm _ s]
    rfl
  intro z hz
  apply le_trans _ (weight_upper hk hs hd hz.1)
  unfold weight
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_right (rpow_le_rpow (abs_nonneg _) (by
    rw [abs_of_pos hz.1,abs_of_nonneg (add_nonneg hu hz.1.le)]
    exact le_add_of_nonneg_left hu) (by positivity)) _

theorem weight_neg_interval (hk : 0 < k) (hs : 1 < s) (hd : 0 < d)
    (hv : v ≤ 0) (huv : u ≤ v) :
    (∫ z in u..v, weight k d z) ≤ factor k s d * area s (v-u) := by
  have he : (fun x => weight k d (-x)) = weight k d := by ext; simp [weight]
  have ht := intervalIntegral.integral_comp_neg (a := u) (b := v) (weight k d)
  rw [he] at ht
  rw [ht,← neg_sub_neg u v]
  exact weight_pos_interval hk hs hd (neg_nonneg.mpr hv) (neg_le_neg huv)

theorem weight_interval (hk : 0 < k) (hs : 1 < s) (hd : 0 < d) (huv : u ≤ v) :
    (∫ z in u..v, weight k d z) ≤ 2 * factor k s d * area s (v-u) := by
  have hs' := zero_lt_one.trans hs
  have hp := factor_pos k s hd
  have hh := mul_nonneg hp.le (area_nonneg hs' (sub_nonneg.mpr huv))
  rw [mul_assoc,two_mul]
  by_cases hu : 0 ≤ u
  · exact le_add_of_le_of_nonneg (weight_pos_interval hk hs hd hu huv) hh
  by_cases hv : v ≤ 0
  · exact le_add_of_le_of_nonneg (weight_neg_interval hk hs hd hv huv) hh
  have hu' := le_of_not_ge hu
  have hv' := le_of_not_ge hv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((weight_cont k hd).intervalIntegrable u 0) ((weight_cont k hd).intervalIntegrable 0 v)]
  apply add_le_add
  · exact (weight_neg_interval hk hs hd le_rfl hu').trans (mul_le_mul_of_nonneg_left
      (area_mono hs' (sub_nonneg.mpr hu') (sub_le_sub hv' le_rfl)) hp.le)
  · exact (weight_pos_interval hk hs hd le_rfl hv').trans (mul_le_mul_of_nonneg_left
      (area_mono hs' (sub_nonneg.mpr hv') (sub_le_sub le_rfl hu')) hp.le)

theorem weight_abs (hk : 0 < k) (hs : 1 < s) (hd : 0 < d) (u v : ℝ) :
    |∫ z in u..v, weight k d z| ≤ 2 * factor k s d * area s |v-u| := by
  have h : ∀ a b : ℝ, a ≤ b →
      |∫ z in a..b, weight k d z| ≤ 2 * factor k s d * area s |b-a| := by
    intro a b hab
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab
      (fun z _ => (weight_pos k hd z).le)),abs_of_nonneg (sub_nonneg.mpr hab)]
    exact weight_interval hk hs hd hab
  rcases le_total u v with he|he
  · exact h _ _ he
  · rw [intervalIntegral.integral_symm,abs_neg,abs_sub_comm]
    exact h _ _ he

end Variation
end Crossing
