module

public import Proofs.Recovery
public import Proofs.GapBounds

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

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem chi_initial (hi : i < T.G.last) : T.χ i T.c = 1 := by
  have := h.sep.groups.tail_ne hi
  have := h.sep.groups.head_ne (hi.trans h.sep.groups.last_lt)
  rw [χ,h.eqs.2.2.1]
  simp only [rect_unit,inv_one,norm_one,mul_one]

def width (n : ℕ) (K : ℝ) := max 1 (matrixCost n ^ 2 * K)

omit h in
theorem width_one (n : ℕ) (K : ℝ) : 1 ≤ width n K := le_max_left ..

theorem chi_uniform (he : 0 < T.ε) (hk : 0 < K) (hm : 0 < μ)
    (hf : T.factorization K μ) (hi : i < T.G.last) (hx : x ∈ Icc T.c T.b) :
    T.χ i x ≤ width n K := by
  have h₁ := h.ratio_decay hf (left_mem_Icc.mpr h.sep.cb.le) hx hi
  rw [h.chi_initial hi,mul_one] at h₁
  apply h₁.trans
  apply le_max_of_le_right
  apply mul_le_of_le_one_right (by positivity)
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (sub_nonneg.mpr hx.1)) he.le)

theorem block_uniform (he : 0 < T.ε) (hk : 0 < K) (hm : 0 < μ)
    (hf : T.factorization K μ) (hi : i < T.G.last) (hx : x ∈ Icc T.c T.b) :
    vol (T.G.q i) (T.V x * T.X) ≤ T.Dvol i x * (width n K)^n * vol (T.G.q i) T.X := by
  have hw := width_one n K
  have hb := Groups.filter_vol (p := fun l => l ≤ n) h.sep.groups hi
    (h.Vdiag hx) (h.Vdet hx) T.X (pow_nonneg (zero_le_one.trans hw) n)
    (fun l hl => (pow_le_pow_left₀ (T.G.ratio_nonneg (T.V x) i)
      (h.chi_uniform he hk hm hf hi hx) l).trans (pow_le_pow_right₀ hw hl))
  have hh (a : Index n (T.G.q i)) : T.G.hits i a ≤ n := by
    refine le_trans ?_ (T.G.q_le i)
    simpa [Groups.hits] using Finset.card_filter_le (Finset.univ : Finset (Fin (T.G.q i)))
      (fun l => a l ∈ T.G.tailRows i)
  simpa only [hh,ite_true] using! hb


def lossCost (n : ℕ) (F L H K : ℝ) := frontCost n F L H * (width n K)^n

omit h in
theorem lossCost_pos (n : ℕ) (F L H K : ℝ) : 0 < lossCost n F L H K :=
  mul_pos (frontCost_pos ..) (pow_pos (one_pos.trans_le (width_one _ _)) _)

theorem measured_bound (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2) (hk : 0 < K) (hm : 0 < μ)
    (hf : T.factorization K μ) (hi : i < T.G.last) (o : Gauge) :
    T.measured o (T.Ux T.b) i ≤ frameVol n F * (T.Dvol i T.b * (width n K)^n *
      vol (T.G.q i) T.X) := by
  have hb := right_mem_Icc.mpr h.sep.cb.le
  cases o
  · rw [measured,h.factor he.1 hs hb,Matrix.mul_assoc]
    exact (vol_mul_le ..).trans (mul_le_mul (h.B_vol hs hb (T.G.q_le i)).1
      (h.block_uniform he.1 hk hm hf hi hb) (norm_nonneg _) (frameVol_pos ..).le)
  rw [h.selected he.1 hs]
  have hd := h.Dpos i hb
  have hv := vol_pos (h.invertX hs) (T.G.q_le i)
  have hw := one_le_pow₀ (n := n) (width_one n K)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (frameVol_one ..))
  exact mul_le_mul (le_mul_of_one_le_right hd.le hw) (prefix_le ..)
    (prefix_pos (h.invertX hs) _).le (by positivity)

theorem lower_loss (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2) (hk : 0 < K) (hm : 0 < μ)
    (hf : T.factorization K μ) (hw : T.majorizes W) (hi : i < T.G.last) (o : Gauge) :
    -(lossCost n F L H₀ K * T.ε) ≤ T.loss o W i := by
  have hb := right_mem_Icc.mpr h.sep.cb.le
  have hd := h.Dpos i hb
  have hv := vol_pos (h.invertX hs) (T.G.q_le i)
  have hf' := frameVol_pos n F
  have ha := h.leading_budget he hs hw hi o
  have hl := h.measured_bound he hs hk hm hf hi o
  let Y := T.measured o (T.Ux T.b) i
  have hh : Y ≤ (lossCost n F L H₀ K * T.load o W i) * Y := by
    apply hl.trans
    rw [show frameVol n F * (T.Dvol i T.b * width n K ^ n * vol (T.G.q i) T.X) =
      frameVol n F * width n K ^ n * (T.Dvol i T.b * vol (T.G.q i) T.X) by ring]
    exact (mul_le_mul_of_nonneg_left ha (mul_nonneg hf'.le
      (pow_nonneg (zero_le_one.trans (width_one ..)) _))).trans_eq (by unfold lossCost frontCost Y;ring)
  have h1 := le_of_mul_le_mul_right (show 1*Y ≤ (lossCost n F L H₀ K * T.load o W i)*Y from (one_mul Y).trans_le hh) (h.measured_pos o i)
  have hc := lossCost_pos n F L H₀ K
  have ht := log_nonneg h1
  rw [Real.log_mul hc.ne' (T.load_pos _ _ _).ne',load,log_exp] at ht
  have hu := log_le_sub_one_of_pos hc
  rw [← neg_mul,← le_div_iff₀ he.1]
  linarith

end Terminal.data
end Crossing

