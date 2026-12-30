module

public import Proofs.LossLower

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}

theorem small_exp (hc : 0 < C) : Tendsto (fun ε => exp (-C/ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun z : ℝ => z⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def,div_eq_mul_inv] using tendsto_exp_atBot.comp
    (hh.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

theorem scale_uniform (n : ℕ) (K : ℝ) (hs : 0 < σ) :
    nearZero fun ε => ∀ m ∈ Icc 1 n, K * scale m 1 ε ≤ σ/4 ∧
      (2 ≤ m → ε*log (1/ε) ≤ scale m 1 ε) := by
  apply (Set.finite_Icc _ _).eventually_all.mpr
  intro m hm
  have ht : Tendsto (fun ε => K * scale m 1 ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (scale_tends hm.1 zero_lt_one).const_mul K
  filter_upwards [ht.eventually_lt_const (by positivity : (0:ℝ) < σ/4),log_small hm.1 zero_lt_one]
    with ε he hu
  exact ⟨he.le,fun h => hu.resolve_left (by omega)⟩

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem eps_delta (he : positiveTime T.ε) : T.ε ≤ T.Δ := by
  rw [delta_eq h.sep.groups]
  exact eps_le_scale h.sep.groups.largest_mem.1 zero_lt_one he.1 he.2.le

theorem gaps_mono (hi : i < T.G.last) (hp : p ∈ Icc T.c T.b) (hx : x ∈ Icc p T.b) :
    T.gaps i p ≤ T.gaps i x := by
  rw [gaps,gaps,← h.sep.gap_split hi hp hx]
  exact le_add_of_nonneg_right ((mul_nonneg h.sep.posG.le (sub_nonneg.mpr hx.1)).trans
    (h.sep.gap_lower hi hp hx))

theorem rough_Q (he : 0 < T.ε) (hu : T.rough D) (hp : p ∈ Icc T.c T.b)
    (hx : x ∈ Icc p T.b) (hf : T.sufficient W o p r) :
    T.Q o W x ≤ exp ((D*T.Δ - r)/T.ε) := by
  apply h.Q_le
  intro i hi
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  refine (mul_le_mul_of_nonneg_left (hu _ hx' i hi) (exp_pos _).le).trans ?_
  rw [← exp_add,← add_div]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hf i hi,h.gaps_mono hi hp hx]) he.le)

theorem pair_sufficient (he : 0 < T.ε) (hu : T.fine D) (hp : p ∈ Icc T.c T.b)
    (hf : T.sufficient W o p (T.ε * log (1/T.ε) - C₀*T.ε)) (hd : 0 < D) :
    T.Q o W p ≤ D * exp C₀ * T.ε := by
  apply h.Q_le
  intro i hi
  refine (mul_le_mul_of_nonneg_left (hu p hp i hi) (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add,← add_div,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [← le_log_iff_exp_le (mul_pos (exp_pos _) he)]
  have ha := hf i hi
  rw [one_div, log_inv] at ha
  rw [log_mul (exp_pos _).ne' he.ne',log_exp, div_le_iff₀ he]
  linarith


theorem multi_sufficient (he : 0 < T.ε) (hu : T.rough D) (hp : p ∈ Icc T.c T.b)
    (hD : T.ε * log (1/T.ε) ≤ T.Δ) (hf : T.sufficient W o p ((D+1)*T.Δ)) :
    T.Q o W p ≤ T.ε := by
  refine (h.rough_Q he hu hp (left_mem_Icc.mpr hp.2) hf).trans ?_
  rw [← le_log_iff_exp_le he,div_le_iff₀ he]
  rw [one_div,log_inv] at hD
  linarith

theorem fixed_Q (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2) (hk : 0 < K) (hm : 0 < μ)
    (hf : T.factorization K μ) (hw : T.majorizes W) (hu : T.rough D)
    (hsmall : (D + lossCost n F L H₀ K)*T.Δ ≤ σ/4)
    (hp : p ∈ Icc T.c T.b) (hx : x ∈ Icc p T.b)
    (hl : T.G.cuts fun i => T.loss o W i ≤ T.gaps i p - σ) :
    T.Q o W x ≤ exp (-3*σ/(4*T.ε)) := by
  have hh : T.sufficient W o p (σ-lossCost n F L H₀ K*T.ε) := by
    intro i hi
    have hh := h.lower_loss he hs hk hm hf hw hi o
    have ha := hl i hi
    have hb := mul_pos (lossCost_pos n F L H₀ K) he.1
    rw [le_sub_comm]
    exact max_le (by linarith) (by linarith)
  refine (h.rough_Q he.1 hu hp hx hh).trans (exp_le_exp.mpr ?_)
  rw [show -3*σ/(4*T.ε) = (-3*σ/4)/T.ε by ring]
  apply div_le_div_of_nonneg_right _ he.1.le
  linarith [mul_le_mul_of_nonneg_left (h.eps_delta he) (lossCost_pos n F L H₀ K).le]

end Terminal.data
end Crossing

