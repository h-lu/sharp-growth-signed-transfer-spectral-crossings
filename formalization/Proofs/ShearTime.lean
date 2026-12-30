module

public import Proofs.Early

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Shear
open Examples Real
variable {u r ε x a b c : ℝ} {A : Path 2}
variable {h t p μ : ℝ}

def balance (h t : ℝ) := exp (4*t) + (1-h)^2 * exp (2*t)

theorem balance_error (hh : h ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc 0 h)
    (he : balance h t = 2) : |t - h/3| ≤ 5*h^2 := by
  have h0 := hh.1
  have h1 := hh.2
  have h2 := ht.1
  have h3 := ht.2
  have ha := add_one_le_exp (4*t)
  have hb := add_one_le_exp (2*t)
  have ht4 := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |4*t| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩))).2
  have ht2 := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |2*t| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩))).2
  have hc : (1-h)^2 ≤ 1 := by nlinarith
  have hd : t^2 ≤ h^2 := by nlinarith
  have hlow : 1 - 2*h + 2*t - 4*h^2 ≤ (1-h)^2 * exp (2*t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg (1-h)))
    nlinarith [mul_nonneg (sq_nonneg h) h2]
  have hupp : (1-h)^2 * exp (2*t) ≤ 1 - 2*h + 2*t + 5*h^2 := by
    have he1 := mul_le_mul_of_nonneg_left (show exp (2*t) - 1 ≤ 2*t + 4*h^2 by nlinarith)
      (sq_nonneg (1-h))
    have he2 := mul_le_of_le_one_left (show 0 ≤ 2*t+4*h^2 by positivity) hc
    linarith
  unfold balance at he
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem balance_root (hh : h ∈ Ioc (0:ℝ) (1/4)) :
    ∃ t ∈ Icc 0 h, balance h t = 2 ∧ |t-h/3| ≤ 5*h^2 := by
  have h0 := hh.1
  have h1 := hh.2
  have hc : Continuous (balance h) := by unfold balance; fun_prop
  have ha : balance h 0 ≤ 2 := by simp only [balance, mul_zero, exp_zero,mul_one]; nlinarith
  have hb : 2 ≤ balance h h := by
    have hi : 1 ≤ exp (2*h) := one_le_exp_iff.mpr (by positivity)
    have hlow := mul_le_mul_of_nonneg_left hi (sq_nonneg (1-h))
    unfold balance
    nlinarith [add_one_le_exp (4*h)]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc h0.le hc.continuousOn (show 2 ∈ Icc
    (balance h 0) (balance h h) from ⟨ha,hb⟩)
  exact ⟨t,ht,he,balance_error hh ht he⟩

def incoming (h : ℝ) : Vec 2 := (-h) • coord 2 0 + coord 2 1

theorem incoming_zero (h : ℝ) : incoming h 0 = -(h : ℂ) := by simp [incoming,coord]
theorem incoming_one (h : ℝ) : incoming h 1 = 1 := by simp [incoming,coord]
theorem incoming_ne (h : ℝ) : incoming h ≠ 0 := by
  intro he
  have h1 := incoming_one h
  rw [he] at h1
  exact zero_ne_one h1

theorem incoming_norm (h : ℝ) : ‖incoming h‖^2 = 1+h^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,incoming_zero,incoming_one]
  simp [sq_abs,add_comm]

theorem unit_incoming_ne (hh : 0 < h) : unit (incoming h) 0 ≠ 0 := by
  have hv := norm_pos_iff.mpr (incoming_ne h)
  rw [unit,PiLp.smul_apply,incoming_zero]
  exact smul_ne_zero (by positivity) (by simp [hh.ne'])

theorem incoming_act (a b c h : ℝ) :
    ‖act (tri a b c) (incoming h)‖^2 = (a*h)^2 + (b-c*h)^2 := by
  rw [act_sq,incoming_zero,incoming_one]
  simp only [mul_neg,mul_one,norm_neg,← sub_eq_neg_add,← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem unit_act_eq {v : Vec 2} {M : Mat 2} (hv : v ≠ 0) (he : ‖act M v‖^2 = ‖v‖^2) :
    ‖act M (unit v)‖ = 1 := by
  rw [unit,act_real_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]


def rEnd (p ε h : ℝ) := p + ε*log h
def uEnd (p ε h : ℝ) := p + ε/2*log (2/(1+h^2))

theorem endpoint_fast (he : 0 < ε) (hh : 0 < h) :
    fast u (rEnd p ε h) ε p * h = slow u ε p := by
  rw [fast,rEnd]
  conv_lhs => rhs; rw [← exp_log hh]
  rw [← exp_add,slow]
  congr 1
  field_simp
  ring

theorem endpoint_slow (he : 0 < ε) (p h : ℝ) :
    (slow (uEnd p ε h) ε p)^2 * 2 = 1+h^2 := by
  rw [slow,uEnd,pow_two,← exp_add]
  rw [show (p - (p+ε/2 * log (2/(1+h^2))))/ε +
    (p - (p+ε/2 * log (2/(1+h^2))))/ε = -log (2/(1+h^2)) by field_simp; ring]
  rw [exp_neg,exp_log (by positivity)]
  field_simp

theorem fast_shift (he : 0 < ε) (u r p t : ℝ) :
    fast u r ε (p+ε*t) = fast u r ε p * exp (2*t) := by
  rw [fast,fast,← exp_add]
  congr 1
  field_simp
  ring

theorem slow_shift (he : 0 < ε) (u p t : ℝ) :
    slow u ε (p+ε*t) = slow u ε p * exp t := by
  rw [slow,slow,← exp_add]
  congr 1
  field_simp
  ring

theorem predicted_endpoint (he : 0 < ε) (hh : 0 < h) :
    ‖act (shear (uEnd p ε h) (rEnd p ε h) ε p false) (unit (incoming h))‖ = 1 := by
  apply unit_act_eq (incoming_ne _)
  rw [false_eq,incoming_act,endpoint_fast he hh,incoming_norm,zero_mul,sub_zero,
    ← mul_two,endpoint_slow he]

theorem true_endpoint (he : 0 < ε) (hh : 0 < h) (hb : balance h t = 2) :
    ‖act (shear (uEnd p ε h) (rEnd p ε h) ε (p+ε*t) true) (unit (incoming h))‖ = 1 := by
  apply unit_act_eq (incoming_ne _)
  rw [true_eq,incoming_act,fast_shift he,slow_shift he,mul_right_comm _ (exp (2*t)),
    endpoint_fast he hh,incoming_norm]
  let y := slow (uEnd p ε h) ε p
  calc
    _ = y^2 * balance h t := by
      rw [balance, show exp (4*t) = exp (2*t)^2 by rw [pow_two,← exp_add]; ring_nf,
        show exp (2*t) = exp t ^ 2 by rw [pow_two,← exp_add]; ring_nf]
      unfold y
      ring
    _ = _ := by rw [hb, endpoint_slow he]

theorem shear_relative_norm (he : 0 < ε) (hh : 0 < h) :
    ‖shear u (rEnd p ε h) ε p true * (shear u (rEnd p ε h) ε p false)⁻¹ - 1‖ = h := by
  rw [true_eq,false_eq,tri_inverse fast_pos slow_pos,tri_mul,
    mul_inv_cancel₀ fast_pos.ne', mul_inv_cancel₀ slow_pos.ne',mul_zero,add_zero]
  have h1 : slow u ε p * (fast u (rEnd p ε h) ε p)⁻¹ = h := by
    rw [← endpoint_fast he hh,mul_right_comm,mul_inv_cancel₀ fast_pos.ne',one_mul]
  rw [h1, ← tri_one,tri_sub, sub_self,sub_zero,norm_lower,abs_of_pos hh]

end Shear
end Crossing
