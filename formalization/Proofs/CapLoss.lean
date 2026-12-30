module

public import Proofs.Margins
public import Proofs.Upper
public import Crossing.Limits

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

theorem exp_small_eps (hr : 0 < r) : nearZero fun ε => exp (-r/ε) ≤ ε := by
  unfold nearZero
  filter_upwards [near_pos, eps_log_tends.eventually_lt_const hr] with ε he hl
  rw [← le_log_iff_exp_le he,div_le_iff₀ he]
  rw [one_div,log_inv] at hl
  linarith

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem cap_majorizes (he : 0 < T.ε) (hu : upper T.A T.ε T.a T.b C (scale m s T.ε)) :
    T.majorizes (T.spectralCap m s C) := by
  intro i hi
  have hc := show T.c ∈ Icc T.a T.b from ⟨h.sep.ac,h.sep.cb.le⟩
  have hq := T.G.q_le i
  rw [spectralCap,← log_le_iff_le_exp (vol_pos (h.invertUx hc) hq),le_div_iff₀ he,mul_comm]
  exact hu _ ⟨h.sep.groups.q_pos (hi.trans h.sep.groups.last_lt),hq⟩ _
    (left_mem_Icc.mpr h.sep.ab) _ hc

theorem cap_loss (he : 0 < T.ε) (ha : ContinuousOn T.A (Icc T.a T.b)) (i : ℕ)
    (m : ℕ) (s C : ℝ) :
    T.loss .largest (T.spectralCap m s C) i =
      C*scale m s T.ε - (growth T.A T.ε (T.G.q i) T.b T.a - S T.A (T.G.q i) T.b T.a) := by
  have hb := vol_pos (h.invertUx (right_mem_Icc.mpr h.sep.ab)) (T.G.q_le i)
  have hi := (continuous_sigma n (T.G.q i)).comp_continuousOn ha
  have hL : IntervalIntegrable (fun y => sigma (T.G.q i) (T.A y)) volume T.a T.c :=
    (hi.mono (by rw [uIcc_of_le h.sep.ac];exact Icc_subset_Icc_right h.sep.cb.le)).intervalIntegrable
  have hR : IntervalIntegrable (fun y => sigma (T.G.q i) (T.A y)) volume T.c T.b :=
    (hi.mono (by rw [uIcc_of_le h.sep.cb.le];exact Icc_subset_Icc_left h.sep.ac)).intervalIntegrable
  have hS : S T.A (T.G.q i) T.c T.a + S T.A (T.G.q i) T.b T.c = S T.A (T.G.q i) T.b T.a := intervalIntegral.integral_add_adjacent_intervals hL hR
  rw [loss,lossAt,measured,spectralCap,log_div (exp_pos _).ne' hb.ne',log_exp,
    mul_sub,mul_div_cancel₀ _ he.ne',← hS,growth]
  unfold Ux
  ring

theorem Q_distance (he : 0 < T.ε) (hm : 0 < μ) (hr : 0 < r) (hf : T.factorization K μ)
    (hl : T.G.cuts fun i => T.loss o W i ≤ μ*r/4)
    (hk : matrixCost n ^ 2 * K * exp (-(μ*r/4)/T.ε) ≤ 1) (hx : x ∈ Icc (T.c+r) T.b) :
    T.Q o W x ≤ exp (-(μ*r/2)/T.ε) := by
  have hx' : x ∈ Icc T.c T.b := ⟨(le_add_of_nonneg_right hr.le).trans hx.1,hx.2⟩
  apply h.Q_le
  intro i hi
  have hc := h.ratio_decay hf (left_mem_Icc.mpr h.sep.cb.le) hx' hi
  rw [h.chi_initial hi,mul_one] at hc
  have hd := (h.chiPos hi hx').trans_le hc
  have hp := pos_of_mul_pos_left hd (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
  apply le_trans _ (mul_le_of_le_one_left (exp_pos _).le hk)
  rw [mul_left_comm,mul_assoc (matrixCost n ^ 2 * K),← exp_add,← exp_add,← add_div,← add_div]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have ha := max_le (hl i hi) (by positivity)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hx.1 hm.le]) he.le)

end Terminal.data
end Crossing

