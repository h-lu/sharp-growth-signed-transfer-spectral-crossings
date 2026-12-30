module

public import Proofs.FrontLog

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

theorem relative_of_log {u v r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : r ≤ 1)
    (h : |log u - log v| ≤ r) : ∃ d : ℝ, |d| ≤ 2*r ∧ u = v*(1+d) := by
  refine ⟨exp (log u - log v) - 1,(abs_exp_sub_one_le (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)),?_⟩
  rw [add_sub_cancel,exp_sub,exp_log hu,exp_log hv,mul_div_cancel₀ _ hv.ne']

theorem combine_vol {u v j k a b w z s t q r d : ℝ}
    (hx : |u - (j+a+w)| ≤ q) (hb : |v - (k+b+w)| ≤ r)
    (hd : b-a = z-s-t) (ht : |t| ≤ d) :
    |(u-v) - (j-k+(-z+s))| ≤ q+r+d := by
  rw [abs_le] at *
  constructor <;> linarith

namespace Terminal.data

def ratioCost (n : ℕ) (F L H K : ℝ) :=
  (1+2*prefCost n F K)*(1+K) + (2*Jcost n F H + traceCost n F L H)

theorem ratioCost_bound (n : ℕ) (F L H : ℝ) (_hk : 0 < K) :
    (1+2*prefCost n F K)*(1+K) ≤ ratioCost n F L H K := by
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num)
    (Jcost_nonneg ..)) (traceCost_nonneg ..))

theorem ratioCost_pos (n : ℕ) (F L H : ℝ) (hk : 0 < K) :
    0 < ratioCost n F L H K := by
  have hp := prefCost_pos n F hk
  exact lt_of_lt_of_le (by positivity) (ratioCost_bound n F L H hk)

variable (h : T.data M L g F H₀)
include h

theorem ratio_log (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b)
    (hi : i < T.G.count) (hk : 0 < K) (hh : T.controlled o W K)
    (hb : T.Q o W T.b ≤ K * T.Q o W x)
    (hp : ratioCost n F L H₀ K * (T.ε + T.Q o W x) ≤ 1) :
    |log (vol (T.G.q i) (T.Ux x) / vol (T.G.q i) (T.Ux T.b)) -
      log (T.J i x / T.J i T.b * exp (-S T.A (T.G.q i) T.b x / T.ε +
        (∫ y in x..T.b, T.leadingTrace i y)))| ≤ ratioCost n F L H₀ K * (T.ε + T.Q o W x) := by
  have hy := right_mem_Icc.mpr h.sep.cb.le
  have hQ := h.Qpos o W hx
  have hB := h.Qpos o W hy
  have hf := prefCost_pos n F hk
  have hl : (1+2*prefCost n F K) * (T.Q o W x + T.Q o W T.b) ≤ 1 := by
    apply le_trans _ hp
    trans ((1+2*prefCost n F K)*(1+K))*T.Q o W x
    · rw [mul_assoc,add_mul (1:ℝ) K,one_mul]
      exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    exact mul_le_mul (ratioCost_bound n F L H₀ hk) (le_add_of_nonneg_left he.le) hQ.le
      (ratioCost_pos n F L H₀ hk).le
  have h₁ := mul_pos hf hQ
  have h₂ := mul_pos hf hB
  have ha := h.front_log he hs hx hi hk hh (by linarith) (by linarith)
  have hc := h.front_log he hs hy hi hk hh (by linarith) (by linarith)
  have hd := h.logD_exact he hi hx hy
  rw [log_div (h.Dpos i hy).ne' (h.Dpos i hx).ne'] at hd
  rw [log_div (vol_pos (h.invertUx ⟨h.sep.ac.trans hx.1,hx.2⟩) (T.G.q_le i)).ne'
      (vol_pos (h.invertUx (right_mem_Icc.mpr h.sep.ab)) (T.G.q_le i)).ne',
    log_mul (div_pos (h.Jpos hx i) (h.Jpos hy i)).ne' (exp_pos _).ne',
    log_div (h.Jpos hx i).ne' (h.Jpos hy i).ne',log_exp,neg_div]
  refine (combine_vol ha hc hd (h.rem_bound he i hx (right_mem_Icc.mpr hx.2))).trans ?_
  have hu := mul_le_mul_of_nonneg_left hb hf.le
  have hv := mul_pos (add_pos one_pos (mul_pos (by norm_num : 0 < (2:ℝ)) hf))
    (add_pos one_pos hk)
  have hm := add_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (Jcost_nonneg n F H₀))
    (traceCost_nonneg n F L H₀)
  unfold ratioCost
  linarith [mul_pos hv he,mul_nonneg hm hQ.le,mul_pos hk hQ]


theorem ratio_result (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b)
    (hk : 0 < K) (hh : T.controlled o W K) (hd : T.decay o W K μ) (hm : 0 < μ)
    (hc : 2*ratioCost n F L H₀ K ≤ C) (hp : C * (T.ε + T.Q o W x) ≤ 1) :
    T.volumeRatio x (C * (T.ε + T.Q o W x)) := by
  have hy := right_mem_Icc.mpr h.sep.cb.le
  intro i hi
  have h₁ := vol_pos (h.invertUx ⟨h.sep.ac.trans hx.1,hx.2⟩) (T.G.q_le i)
  have h₂ := vol_pos (h.invertUx (right_mem_Icc.mpr h.sep.ab)) (T.G.q_le i)
  have hq := add_pos he (h.Qpos o W hx)
  have hl := (mul_le_mul_of_nonneg_right (show ratioCost n F L H₀ K ≤ C by
    linarith [ratioCost_pos n F L H₀ hk]) hq.le).trans hp
  have hr := h.ratio_log he hs hx hi hk hh (h.Q_after he hk hm hd hx (right_mem_Icc.mpr hx.2)) hl
  obtain ⟨d,hb,hf⟩ := relative_of_log (div_pos h₁ h₂)
    (mul_pos (div_pos (h.Jpos hx i) (h.Jpos hy i)) (exp_pos _)) hl hr
  rw [← mul_assoc] at hb
  exact ⟨d,hb.trans (mul_le_mul_of_nonneg_right hc hq.le),hf⟩

end Terminal.data
end Crossing

