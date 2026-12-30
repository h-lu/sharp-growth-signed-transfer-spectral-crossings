module

public import Proofs.PulseLoss
public import Proofs.FirstAdvance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace PulseReturn
open Examples Perron Border Real
variable {r : ℕ} {u : ℝ → ℝ} {ε d a b x t p q l m δ C c γ α : ℝ} {A : Path (r+1)}

variable {F : Path r} {M K H L E C₁ z : ℝ}

theorem pathData.pred (h : pathData A u q l ε) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖act ((experiment A ε).Y x) (coord (r+1) 0)‖ = exp ((4*x-q-l)/ε) := by
  rw [h.Y hx,moved,smul_act,norm_smul,Real.norm_of_nonneg (show 0 < weightAt q ε x from exp_pos _).le]
  change _ = headAt q l ε x
  rw [← weight_ratio]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) Shear.ratio_pos.le).mp
  rw [lower_vector,Complex.norm_of_nonneg Shear.ratio_pos.le]
  simp

theorem pathData.true_bound (h : pathData A u q l ε) (hx : x ∈ Icc (0:ℝ) 1) :
    let y := weightAt q ε x * radius (slowBlock r u ε) ε 0 (coord r 0) x
    y ≤ radius A ε (-1) (coord (r+1) 0) x ∧
    radius A ε (-1) (coord (r+1) 0) x ≤ headAt q l ε x + y := by
  have hx' : U A ε x (-1) = _ := (h.2 x hx).2
  have hw : 0 < weightAt q ε x := exp_pos _
  dsimp only [radius]
  rw [hx',moved,smul_act,norm_smul,Real.norm_of_nonneg hw.le,← weight_ratio,← mul_add]
  simp only [ite_true]
  constructor
  · exact mul_le_mul_of_nonneg_left (lower_first ..).2.1 hw.le
  apply mul_le_mul_of_nonneg_left _ hw.le
  refine (lower_first ..).2.2.trans_eq ?_
  rw [Complex.norm_of_nonneg Shear.ratio_pos.le]

theorem pathData.at_p [NeZero r] (h : pathData A u q l ε) (hp : p ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (hu : pulse r u) (hM : 0 < M) (hC : M+4 ≤ C₁)
    (hq : q = 3*p+γ*d*p+C₁*ε) (hl : p-l ≤ γ*d*p)
    (hg : |level (slowBlock r u ε) ε 0 (coord r 0) p - γ*d*p| ≤ M*ε) :
    let v := coord (r+1) 0
    radius A ε (-1) v p ∈ Icc (exp (-(C₁+M))) (1/2) ∧
    level A ε (-1) v p ∈ Ico (-(C₁+M)*ε) 0 := by
  have hv := norm_ne_zero_iff.mp ((norm_coord (Nat.pos_of_ne_zero (NeZero.ne r))).trans_ne one_ne_zero)
  have hr := radius_pos zero_le_one (slow_smooth _ hu ε 0).continuous.integrableOn_Icc
    (left_mem_Icc.mpr zero_le_one) hp hv ε
  let y := weightAt q ε p * radius (slowBlock r u ε) ε 0 (coord r 0) p
  have hy : 0 < y := mul_pos (exp_pos _) hr
  have hy' : ε * log y =
      3*p-q + level (slowBlock r u ε) ε 0 (coord r 0) p := by
    unfold y weightAt level
    rw [log_mul (exp_pos _).ne' hr.ne',log_exp,mul_add,mul_div_cancel₀ _ he.ne']
  have hd := h.true_bound hp
  have hy1 : exp (-(C₁+M)) ≤ y := by
    rw [← le_log_iff_exp_le hy]
    apply le_of_mul_le_mul_left _ he
    nlinarith [(abs_le.mp hg).1]
  have hi := hy1.trans hd.1
  have hr' := (exp_pos _).trans_le hi
  have he4 : exp (-4) ≤ 1/4 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])
  have hy2 : y ≤ 1/4 := by
    refine le_trans ?_ he4
    rw [← log_le_iff_le_exp hy]
    apply le_of_mul_le_mul_left _ he
    nlinarith [(abs_le.mp hg).2]
  have hz : headAt q l ε p ≤ 1/4 := by
    refine le_trans (exp_le_exp.mpr ?_) he4
    rw [div_le_iff₀ he];nlinarith
  have hj : radius A ε (-1) (coord (r+1) 0) p ≤ 1/2 := hd.2.trans ((add_le_add hz hy2).trans_eq (by norm_num))
  refine ⟨⟨hi,hj⟩,?_,(level_neg he hr').mpr (hj.trans_lt (by norm_num))⟩
  rw [level,mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_log_iff_exp_le hr').mpr hi) he.le

theorem first_near (h : smoothEntry A ε) (hp : p ∈ Icc (0:ℝ) 1) (he : 0 < ε)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, radial (A t) 1)
    (hs : level A ε (-1) (coord (r+1) 0) p ∈ Ico (-E*ε) 0) (he' : p+E*ε ≤ 1) :
    ∃ x ∈ Ioc p (p+E*ε), firstReturn A ε (-1) 1 (coord (r+1) 0) x := by
  have ha : (-1:ℝ) ≤ 0 := by norm_num
  have hb := ha.trans zero_le_one
  have hI : IntegrableOn A (Icc (-1) 1) := (h.1 0).continuousOn.integrableOn_Icc
  have hn := norm_coord (Nat.zero_lt_succ r)
  have hv := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have sl {x y : ℝ} := level_slope (x := x) (y := y) ha zero_le_one hI (left_mem_Icc.mpr hb) hv he hd
  have hc := level_cont hb hI (left_mem_Icc.mpr hb) hv ε
  have hap : -1 < p := by linarith [hp.1]
  have hi : ∀ y ∈ Ioc (-1:ℝ) p, level A ε (-1) (coord (r+1) 0) y < 0 := by
    intro y hy
    rcases le_total y 0 with hh | hh
    · have hr := radius_pos hb hI (left_mem_Icc.mpr hb) ⟨hy.1.le,hy.2.trans hp.2⟩ hv ε
      exact (level_neg he hr).mpr ((h.2.2 _ hn).2.2.2 y ⟨hy.1,hh⟩)
    have hxy := sl (show y ∈ Icc (0:ℝ) 1 from ⟨hh,hy.2.trans hp.2⟩) hp hy.2
    linarith [hy.2,hs.2]
  have hu := sl hp (right_mem_Icc.mpr zero_le_one) hp.2
  obtain ⟨x,hx,hz⟩ := first_after hap hp.2 (hc.mono (Icc_subset_Icc_left hap.le)) hi
    (by linarith [hs.1])
  have hw := sl hp (show x ∈ Icc (0:ℝ) 1 from ⟨hp.1.trans hx.1.le,hx.2⟩) hx.1.le
  exact ⟨x,⟨hx.1,by linarith [hs.1,hz.2.1]⟩,(firstReturn_iff hb he hI hv).mpr hz⟩


theorem log_discrepancy (h : pathData A u q l ε) (hp : p ∈ Icc (0:ℝ) 1) (he : 0 < ε)
    (hd : 0 < d) (hz : q+l = 4*p+4*(H*d)+C₁*ε)
    (hE : E*ε ≤ H*d/2) (hC : 0 ≤ C₁ ∧ C₁ ≤ E)
    (hc : c ≤ H/2) (hH : 5*H ≤ C) (hc' : 0 < c)
    (hs : level A ε (-1) (coord (r+1) 0) p ∈ Ico (-E*ε) 0) :
    let T := experiment A ε
    let v := coord (r+1) 0
    comparable |ε * log (‖act (T.Ux p) v‖ / ‖act (T.Y p) v‖)| d c C := by
  have hI : IntegrableOn A (Icc (-1) 1) := (h.1.1 0).continuousOn.integrableOn_Icc
  have hv := norm_ne_zero_iff.mp ((norm_coord (Nat.zero_lt_succ r)).trans_ne one_ne_zero)
  have hr := radius_pos (by norm_num) hI (left_mem_Icc.mpr (by norm_num))
    (show p ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hp.1],hp.2⟩) hv ε
  dsimp only
  rw [h.pred hp]
  change comparable |ε * log (radius A ε (-1) (coord (r+1) 0) p / _)| d c C
  rw [log_div hr.ne' (exp_pos _).ne',log_exp,mul_sub,mul_div_cancel₀ _ he.ne']
  change comparable |level A ε (-1) (coord (r+1) 0) p - _| d c C
  have hu := mul_le_mul_of_nonneg_right hC.2 he.le
  have hv' := mul_nonneg hC.1 he.le
  have hl := mul_le_mul_of_nonneg_right hc hd.le
  have hh := mul_le_mul_of_nonneg_right hH hd.le
  have ht := mul_pos hc' hd
  exact ⟨le_trans (by linarith [hs.1]) (le_abs_self _),
    abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩⟩

theorem time_difference (he : 0 < ε) (hd : 0 < d) (hz : z = p+H*d+C₁*ε/4)
    (hE : E*ε ≤ H*d/2) (hC : 0 ≤ C₁ ∧ C₁ ≤ E)
    (hc : c ≤ H/2) (hH : 5*H ≤ C) (hc' : 0 < c) (hEC : E ≤ C)
    (hx : x ∈ Ioc p (p+E*ε)) :
    |x-p| ≤ C*ε ∧ comparable (z-x) d c C ∧ comparable ((z-x)/ε) (d/ε) c C := by
  have hu := mul_le_mul_of_nonneg_right hC.2 he.le
  have hv := mul_nonneg hC.1 he.le
  have hl := mul_le_mul_of_nonneg_right hc hd.le
  have hh := mul_le_mul_of_nonneg_right hH hd.le
  have ht := mul_pos hc' hd
  have h : comparable (z-x) d c C := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  refine ⟨?_,h,?_⟩
  · rw [abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2,mul_le_mul_of_nonneg_right hEC he.le]
  · unfold comparable
    rw [← mul_div_assoc,← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right h.1 he.le,div_le_div_of_nonneg_right h.2 he.le⟩

end PulseReturn
end Crossing
