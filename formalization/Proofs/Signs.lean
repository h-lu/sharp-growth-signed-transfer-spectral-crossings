module

public import Proofs.ShearLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Shear
open Examples Real
variable {u r ε x a b c : ℝ} {A : Path 2}

theorem sq_ratio_identity (u r ε x : ℝ) :
    (slow u ε x)^2 = (fast u r ε x)^2 * exp (2*(r-x)/ε) := by
  rw [slow,fast,pow_two,pow_two, ← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem log_signed {α β γ : ℝ} (hq : 0 < γ) (ha : α^2 = β^2*(1+γ))
    (hb : 0 < β) : ε * log (α/β) = ε/2 * log (1+γ) := by
  have hh : (α/β)^2 = 1+γ := by rw [div_pow,ha]; field_simp
  rw [← hh,log_pow]
  push_cast
  ring

theorem plus_log (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    let T := experiment A ε
    let v := coord 2 0
    ε * log (‖act (T.Ux x) v‖ / ‖act (T.Y x) v‖) =
      ε/2 * log (1+exp (2*(r-x)/ε)) := by
  dsimp only
  rw [experiment_U h hx,experiment_Y h hx,true_eq,false_eq]
  have hb : ‖act (tri (fast u r ε x) (slow u ε x) 0) (coord 2 0)‖ = fast u r ε x := by
    apply (sq_eq_sq₀ (norm_nonneg _) fast_pos.le).mp
    rw [act_coord_sq,zero_pow (by decide),add_zero]
  rw [hb]
  exact log_signed (exp_pos _) (by rw [act_coord_sq, sq_ratio_identity u r ε x]; ring) fast_pos

theorem act_difference (a b c : ℝ) :
    ‖act (tri a b c) (coord 2 0 - coord 2 1)‖^2 = a^2 + (c-b)^2 := by
  rw [act_sq]
  simp [coord,sq_abs]
  rw [← sub_eq_add_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem minus_log (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    let T := experiment A ε
    let v := coord 2 0 - coord 2 1
    ε * log (‖act (T.Ux x) v‖ / ‖act (T.Y x) v‖) =
      -(ε/2 * log (1+exp (2*(r-x)/ε))) := by
  dsimp only
  rw [experiment_U h hx,experiment_Y h hx,true_eq,false_eq]
  have hb : ‖act (tri (fast u r ε x) (slow u ε x) (slow u ε x))
      (coord 2 0 - coord 2 1)‖ = fast u r ε x := by
    apply (sq_eq_sq₀ (norm_nonneg _) fast_pos.le).mp
    rw [act_difference,sub_self,zero_pow (by decide),add_zero]
  rw [hb, ← inv_div,log_inv,mul_neg]
  congr 1
  exact log_signed (exp_pos _) (by
    rw [act_difference,zero_sub,neg_sq,sq_ratio_identity u r ε x]; ring) fast_pos

theorem shear_signs (h : shearPath A u r ε) (he : 0 < ε) (hx : x ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) : shearSigns A x r ε 1 := by
  have h1 := log_weight_small hr he
  have hh : |ε * log (weight (ratio r ε 0))| ≤ 1 * ε := by
    rw [abs_of_nonneg (mul_nonneg he.le h1.1),one_mul]
    exact mul_le_of_le_one_right he.le h1.2
  refine ⟨?_,?_,plus_log h hx,minus_log h hx⟩
  · rw [experiment_selected h he,add_sub_cancel_left]
    exact hh
  · rw [q_selected_log h he hx hr,add_sub_cancel_left]
    exact hh

theorem log_sum_approx (he : 0 < ε) (ha : 0 ≤ a) :
    |ε/2 * log (1+exp (2*a/ε)) - a| ≤ ε := by
  let t := 2*a/ε
  have ht : 0 ≤ t := by unfold t; positivity
  have hl := log_le_log (exp_pos t) (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
  rw [log_exp] at hl
  have hu := log_le_log (show 0 < 1 + exp t by positivity)
    (show 1 + exp t ≤ 2 * exp t by linarith [one_le_exp_iff.mpr ht])
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hu
  have hx : ε * t = 2*a := mul_div_cancel₀ _ he.ne'
  change |ε/2 * log (1+exp t) - a| ≤ ε
  have hl' : log 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end Shear
open Examples Shear

theorem shearTwoSigns (p u r : ℝ) (hp : 0 < p) (hu : p < u) (hu₁ : u < 1)
    (hr : 1 < r) (hr₁ : r < 2-u) :
    ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), nearZero fun ε =>
      ∀ A, shearPath A u r ε →
        let T := experiment A ε
        shearSigns A p r ε C ∧ |T.Q .largest (actualCap T) 1 - 1| ≤ η ∧
        |ε/2 * Real.log (1+Real.exp (2*(r-p)/ε)) - (r-p)| ≤ η := by
  refine ⟨1,zero_lt_one,?_⟩
  intro η hη
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually (gt_mem_nhds hη),
    eps_tends.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    (q_tends hr).eventually (Metric.ball_mem_nhds 1 hη)] with ε he hs he' hq
  intro A hA
  refine ⟨shear_signs hA he ⟨hp.le,(hu.trans hu₁).le⟩ (zero_lt_one.trans hr).le,?_,
    (log_sum_approx he (sub_nonneg.mpr ((hu.trans hu₁).trans hr).le)).trans (le_of_lt hs)⟩
  rw [q_largest_ratio hA ⟨he,le_of_lt he'⟩ hr.le]
  exact (show |weight (ratio r ε 0)/weight (ratio r ε 1) - 1| < η by
    rw [← Real.dist_eq]; exact hq).le

end Crossing
