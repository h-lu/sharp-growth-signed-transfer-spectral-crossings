module

public import Proofs.InputShift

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
variable {l j₁ j₂ : Fin n}
open BlockFlows
variable {M₁ : ℝ}

theorem twoSided.log_vol_right [NeZero n] {X : Mat n} (h : twoSided Z C)
    (hz : Z.det ≠ 0) (hx : X.det ≠ 0) (hi : i ≤ n) :
    |Real.log (Crossing.vol i (X*Z)) - Real.log (Crossing.vol i X)| ≤ n*C := by
  have ha := vol_pos (det_prod hx hz) hi
  have hb := vol_pos hx hi
  apply log_exp_ratio ha hb ((vol_mul_le ..).trans (mul_le_mul_of_nonneg_left (h.vol hi).1 hb.le))
  have hh := vol_mul_le (X*Z) Z⁻¹ i
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hz)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (h.vol hi).2 ha.le)

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem orig_from_multiplier (Z : Mat n) : T.Ux T.b * T.multiplier Z = Z :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr
    (h.invertUx (right_mem_Icc.mpr h.sep.ab)))

theorem log_measured (hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε) (ht : tiny T.ε ≤ 1/2)
    (o : Gauge) (i : ℕ) :
    0 < T.measured o Z i ∧
    |log (T.measured o Z i) - log (T.measured o (T.Ux T.b) i)| ≤ n*(2*tiny T.ε) := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have hm := h.multiplier_det hz ht
  have hy := h.invertUx (right_mem_Icc.mpr h.sep.ab)
  have hh := twoSided.from_small hz ht
  rw [← h.orig_from_multiplier Z]
  cases o
  · exact ⟨vol_pos (det_prod hy hm) (T.G.q_le i), hh.log_vol_right hm hy (T.G.q_le i)⟩
  have hp := det_prod (det_inv (h.frame.det (right_mem_Icc.mpr h.sep.cb.le))) hy
  rw [measured,← Matrix.mul_assoc]
  exact ⟨prefix_pos (det_prod hp hm) _,hh.log_prefix hm hp _⟩

theorem log_input (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε)
    (ht : tiny T.ε ≤ 1/2) (hw : T.majorizes W) (o : Gauge) (hi : i < T.G.last) :
    |T.lossAt o (T.enlarged W) Z i - T.loss o W i| ≤ 3*n*T.ε*tiny T.ε := by
  have hq := h.Wpos hw hi
  have hr := tiny_pos T.ε
  obtain ⟨hp,hl⟩ := h.log_measured hz ht o i
  have hh := h.measured_pos o i
  have h₁ : (T.G.q i : ℝ)*log (1 + tiny T.ε) ≤ n*tiny T.ε := by
    exact mul_le_mul (Nat.cast_le.mpr (T.G.q_le i))
      ((log_le_sub_one_of_pos (by positivity)).trans (by linarith))
      (log_nonneg (by linarith)) (by positivity)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (T.G.q i))
    (log_nonneg (show 1 ≤ 1 + tiny T.ε by linarith))
  rw [loss,lossAt,lossAt,add_sub_add_left_eq_sub,enlarged,
    log_div (by positivity) hp.ne',log_mul (by positivity) hq.ne',log_pow,log_div hq.ne' hh.ne',
    ← mul_sub,abs_mul,abs_of_pos he,show 3*(n:ℝ)*T.ε*tiny T.ε = T.ε*(3*n*tiny T.ε) by ring]
  apply mul_le_mul_of_nonneg_left _ he.le
  rw [abs_le] at hl ⊢
  constructor <;> linarith


theorem Q_input (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε)
    (ht : tiny T.ε ≤ 1/2) (hw : T.majorizes W) (o : Gauge) (hx : x ∈ Icc T.c T.b)
    (hc : 6*(n:ℝ) ≤ C) (hs : C*tiny T.ε ≤ 1) :
    T.Qof o (T.enlarged W) Z x ≤ (1+C*tiny T.ε)*T.Q o W x := by
  have hr := tiny_pos T.ε
  have h₁ : 3*n*tiny T.ε ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : 3*(n:ℝ) ≤ C) hr.le) hs
  have h₂ : exp (3*n*tiny T.ε) ≤ 1+C*tiny T.ε := by
    have h' := abs_exp_sub_one_le (show |3*n*tiny T.ε| ≤ 1 by rwa [abs_of_nonneg (by positivity)])
    rw [abs_of_nonneg (by positivity : 0 ≤ 3*n*tiny T.ε)] at h'
    linarith [(abs_le.mp h').2,mul_le_mul_of_nonneg_right hc hr.le]
  apply h.Qof_le
  intro i hi
  have h₃ := (abs_max_sub_max_le_abs _ _ 0).trans (h.log_input he hz ht hw o hi)
  have hm : max (T.lossAt o (T.enlarged W) Z i) 0 / T.ε ≤
      3*n*tiny T.ε + max (T.loss o W i) 0 / T.ε := by
    rw [div_le_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
    linarith [(abs_le.mp h₃).2]
  apply le_trans _ (mul_le_mul h₂ (weighted_le hi x)
    (show 0 ≤ T.weighted o W i x from mul_nonneg (exp_pos _).le (h.chiPos hi hx).le)
    (by have : 0 ≤ C := (by positivity : 0 ≤ 6*(n:ℝ)).trans hc;positivity))
  rw [weighted,← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hm) (h.chiPos hi hx).le

end Terminal.data
end Crossing

