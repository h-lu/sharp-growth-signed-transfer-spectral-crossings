module

public import Proofs.ShearTime
public import Proofs.FrameSpectrum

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

theorem r_tends (p μ : ℝ) :
    Tendsto (fun ε => rEnd p ε (ε^μ)) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have ht := ((eps_log_tends.const_mul μ).neg).const_add p
  rw [mul_zero,neg_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [near_pos] with ε he
  rw [rEnd,log_rpow he,one_div,log_inv]
  ring

theorem u_range (he : 0 < ε) (hh : h ∈ Ioc (0:ℝ) (1/4)) :
    uEnd p ε h ∈ Icc p (p+ε) := by
  have hd : 0 < 1 + h^2 := by positivity
  have ha : 1 ≤ 2/(1+h^2) := (one_le_div hd).mpr (by nlinarith [hh.1,hh.2])
  have hb : 2/(1+h^2) ≤ 2 := (div_le_iff₀ hd).mpr (by nlinarith)
  have hc := log_nonneg ha
  have hd' := (log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one ha)).trans
    (show 2/(1+h^2)-1 ≤ 1 by linarith)
  unfold uEnd
  constructor <;> nlinarith

theorem q_endpoint (he : 0 < ε) (hh : 0 < h) (hp : p ∈ Icc (0:ℝ) 1)
    (hr : rEnd p ε h ∈ Icc ε 1) (ha : shearPath A u (rEnd p ε h) ε) :
    let T := experiment A ε
    comparable (T.Q .largest (actualCap T) p) h (exp (-1)) (max 5 (exp 1)) := by
  let T := experiment A ε
  let L := T.loss .largest (actualCap T) 0
  have hL : |L - rEnd p ε h| ≤ ε := largest_error ha he ⟨he.le.trans hr.1,hr.2⟩
  have hL' : 0 ≤ L := by linarith [(abs_le.mp hL).1,hr.1]
  have heq : T.Q .largest (actualCap T) p = exp ((L - rEnd p ε h)/ε) * h := by
    rw [q_value ha he hp hL']
    conv_rhs => rhs; rw [← exp_log hh]
    rw [← exp_add]
    apply congrArg exp
    change (L - p)/ε = _
    rw [rEnd]
    field_simp
    ring
  have h1 : -1 ≤ (L - rEnd p ε h)/ε := (le_div_iff₀ he).mpr (by linarith [(abs_le.mp hL).1])
  have h2 : (L - rEnd p ε h)/ε ≤ 1 := (div_le_iff₀ he).mpr (by linarith [(abs_le.mp hL).2])
  change comparable (T.Q .largest (actualCap T) p) _ _ _
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr h1) hh.le,
    mul_le_mul_of_nonneg_right ((exp_le_exp.mpr h2).trans (le_max_right _ _)) hh.le⟩

theorem endpoint_data (he : 0 < ε) (hh : ε^μ ∈ Ioc (0:ℝ) (1/4)) (hp : p ∈ Icc (0:ℝ) 1)
    (hr : rEnd p ε (ε^μ) ∈ Icc ε 1) (hp' : p+ε ≤ 1)
    (ha : shearPath A (uEnd p ε (ε^μ)) (rEnd p ε (ε^μ)) ε) :
    shearThreshold A p ε μ (exp (-1)) (max 5 (exp 1)) := by
  let h := ε^μ
  have hC : 5 ≤ max 5 (exp 1) := le_max_left _ _
  refine ⟨?_,q_endpoint he hh.1 hp hr ha,?_,?_,?_⟩
  · exact (largest_error ha he ⟨he.le.trans hr.1,hr.2⟩).trans
      (le_mul_of_one_le_left he.le (by linarith))
  · rw [experiment_U ha hp,experiment_Y ha hp]
    exact shear_relative_norm he hh.1
  · rw [experiment_Y ha hp]
    exact predicted_endpoint he hh.1
  · obtain ⟨t,ht,hb,ht'⟩ := balance_root hh
    have ht0 := ht.1
    have ht1 : t ≤ 1 := by linarith [ht.2,hh.2]
    have hx : p + ε*t ∈ Icc (0:ℝ) 1 :=
      ⟨add_nonneg hp.1 (mul_nonneg he.le ht0),
        (add_le_add_right (mul_le_of_le_one_right he.le ht1) _).trans hp'⟩
    exact ⟨t,first_of_shear ha he (unit_norm (incoming_ne h)) (unit_incoming_ne hh.1)
      hx (true_endpoint he hh.1 hb),hb,
      ht'.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩

end Shear
open Examples Shear

theorem shearEndpoint (p μ : ℝ) (hp : p ∈ Ioo 0 1) (hm : 0 < μ) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ nearZero fun ε =>
      let h := ε^μ
      let r := p+ε*Real.log h
      let u := p+ε/2*Real.log (2/(1+h^2))
      (∃ A, shearPath A u r ε) ∧ ∀ A, shearPath A u r ε → shearThreshold A p ε μ c C := by
  have hp2 : 0 < p/2 := half_pos hp.1
  obtain ⟨_,_,hc⟩ := shear_uniform (m := 1) hp2
  refine ⟨_,_,Real.exp_pos (-1),lt_of_lt_of_le (by norm_num : (0:ℝ)<5)
    (le_max_left 5 (Real.exp 1)),?_⟩
  unfold nearZero
  filter_upwards [near_pos,hc,eps_tends.eventually (gt_mem_nhds hp2),
    eps_tends.eventually (gt_mem_nhds (sub_pos.mpr hp.2)),
    (pos_power_tends hm).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    (r_tends p μ).eventually (Ioo_mem_nhds (half_lt_self hp.1) hp.2)] with ε he hs he' he'' hh hr
  have ht : ε^μ ∈ Ioc (0:ℝ) (1/4) := ⟨Real.rpow_pos_of_pos he _,le_of_lt hh⟩
  have hpe : p+ε ≤ 1 := by linarith [(show ε < 1-p from he'')]
  have hu := u_range (p := p) he ht
  have hrr : rEnd p ε (ε^μ) ∈ Icc (p/2) 1 := Ioo_subset_Icc_self hr
  obtain ⟨A,hA,_⟩ := hs _ ⟨(half_lt_self hp.1).le.trans hu.1,hu.2.trans hpe⟩ _ hrr
  exact ⟨⟨A,hA⟩,fun _ ha => endpoint_data he ht (Ioo_subset_Icc_self hp)
    ⟨(le_of_lt he').trans hrr.1,hrr.2⟩ hpe ha⟩

end Crossing
