module

public import Proofs.LossAmplitudes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

theorem unit_rescale (hc : 0 < c) (z : Vec n) : unit (c • z) = unit z := by
  rw [unit,unit,norm_smul,Real.norm_of_nonneg hc.le,_root_.mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ hc.ne',mul_one]

theorem Side.real_scale (inn : Side n) (ε : ℝ) : realMat (inn.scaleMat ε) := by
  intro i j
  rw [scaleMat,Groups.dilate,diagonal_apply]
  split <;> simp

theorem Side.valid.choose_input (hi : inn.valid ε τ B) (hs : supported (inn.G.part 0) z)
    (hz : z ≠ 0) :
    ∃ v : Vec n, ‖v‖ = 1 ∧ supported (inn.G.part 0) (act inn.T v) ∧
      unit (inn.incident ε v) = unit z ∧ (realVec z → realMat inn.H → realMat inn.T → realVec v) := by
  let w := act inn.T⁻¹ (act (inn.V ε)⁻¹ z)
  have hv := Spectral.act_nonzero (det_inv hi.Tbound.1) (Spectral.act_nonzero (det_inv hi.Vdet) hz)
  have hw : act inn.T w = act (inn.V ε)⁻¹ z := by
    unfold w
    rw [← act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi.Tbound.1),act_one]
  refine ⟨unit w,unit_norm hv,?_,?_,?_⟩
  · have hd : inn.G.diag (inn.V ε) = inn.V ε := Groups.diag_mul
      (inn.G.dilate_diag (inn.rate ε)) hi.2.2.2.1
    rw [unit,act_scale,hw]
    exact (hs.act (Groups.diag_inv hd hi.Vdet)).smul _
  · rw [incident,act_mul]
    conv_lhs => arg 1; arg 2; arg 2; rw [unit]
    rw [act_scale,hw,act_scale,← act_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi.Vdet),act_one]
    exact unit_rescale (inv_pos.mpr (norm_pos_iff.mpr hv)) _
  intro hr hh ht
  have hr' : realMat (inn.V ε) := (inn.real_scale ε).mul hh
  exact ((ht.inv hi.Tbound.1).action ((hr'.inv hi.Vdet).action hr)).unit

namespace LossPlan
variable {L : ℕ → EReal}

def budget (n : ℕ) (δ B : ℝ) := |log (lower n δ B)| + |log (upper n δ B)|

theorem amp_error (he : 0 < ε) (ha : 0 < a) (hb : 0 < b)
    (hx : a * exp (-r/ε) ≤ x) (hy : x ≤ b * exp (-r/ε)) :
    |(- (ε * log x))-r| ≤ (|log a| + |log b|) * ε := by
  have hp := exp_pos (-r/ε)
  have hu : b ≤ exp (|log a|+|log b|) :=
    (log_le_iff_le_exp hb).mp ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hl : a⁻¹ ≤ exp (|log a|+|log b|) := by
    rw [← log_le_iff_le_exp (inv_pos.mpr ha),log_inv]
    exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hp' := (mul_pos ha hp).trans_le hx
  have h₁ := hy.trans (mul_le_mul_of_nonneg_right hu hp.le)
  have h₂ := (le_inv_mul_iff₀ ha).mpr hx
  have hh := log_exp_ratio hp' hp (by rw [mul_comm];exact h₁)
    (by rw [mul_comm];exact h₂.trans (mul_le_mul_of_nonneg_right hl hp'.le))
  have h := mul_le_mul_of_nonneg_right hh he.le
  rw [log_exp,mul_comm _ ε,← abs_of_pos he,← abs_mul,abs_of_pos he,mul_sub,mul_div_cancel₀ _ he.ne'] at h
  rw [show -(ε * log x)-r = -(ε * log x - -r) by ring,abs_neg]
  exact h

theorem produce (hg : G.valid) (hp : 0 < J.card) (he : 0 < ε) (hd : 0 < δ)
    (hb : 0 < B) (hz : invBound Z B)
    (h : ∀ i ≤ G.reach J.card, maximalRank Z (G.headRows i) J δ)
    (hL : decreasingLosses (G.reach J.card) L) (hC : budget n δ B ≤ C) :
    ∃ z : Vec n, supported J z ∧ (realMat Z → realVec z) ∧ z ≠ 0 ∧
      realizesLosses (G.reach J.card) L (lossList G Z ε z) (C*ε) := by
  obtain ⟨z,hs,hr,hl,hu,ha⟩ := prescribed_rows hg hp he hd hb hz h hL
  refine ⟨z,hs,hr,norm_pos_iff.mp (by linarith),?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := ha i hi
  obtain ⟨h₁,h₂⟩ := distance_bounds hb hz hl hu h₁ h₂
  rcases hL.entry hi with ht|⟨r,_,hw⟩
  · rw [ht,amp_top,mul_zero] at h₂
    have hk := le_antisymm h₂ Metric.infDist_nonneg
    exact Or.inl ⟨ht,by simp [lossList,logWeight,hk]⟩
  rw [hw,amp_real] at h₁ h₂
  have hp := width_pos n hd
  have hv : 0 < lower n δ B := by unfold lower;positivity
  have hu' : 0 < upper n δ B := by unfold upper rowCost;positivity
  have hx := (mul_pos hv (exp_pos _)).trans_le h₁
  rw [lossList,logWeight,ite_eq_right hx.ne',← EReal.coe_neg]
  exact Or.inr ⟨r,_,hw,rfl,(amp_error he hv hu' h₁ h₂).trans (mul_le_mul_of_nonneg_right hC he.le)⟩

theorem choose (ho : out.valid ε τ B) (hi : inn.valid ε τ B) (he : 0 < ε) (hd : 0 < δ)
    (hb : 0 < B) (hz : invBound Z B) (ha : onIncoming out inn Z δ)
    (hL : decreasingLosses (out.G.reach (inn.G.size 0)) L) (hC : budget n δ B ≤ C) :
    ∃ v : Vec n, ‖v‖ = 1 ∧ supported (inn.G.part 0) (act inn.T v) ∧
      realizesLosses (out.G.reach (inn.G.size 0)) L
        (lossList out.G Z ε (inn.incident ε v)) (C*ε) ∧
      (realMat Z → realMat inn.H → realMat inn.T → realVec v) := by
  obtain ⟨z,hs,hr,hz',hh⟩ := produce (J := inn.G.part 0) ho.1 (hi.1.size_pos hi.1.card_pos)
    he hd hb hz ha hL hC
  obtain ⟨v,hv,hs',hw,hr'⟩ := hi.choose_input hs hz'
  refine ⟨v,hv,hs',?_,fun h => hr' (hr h)⟩
  have hl : lossList out.G Z ε (inn.incident ε v) = lossList out.G Z ε z := by
    funext i
    rw [lossList,lossList,kernelDistance,kernelDistance,hw]
  rw [hl]
  exact hh

end LossPlan
end Crossing

