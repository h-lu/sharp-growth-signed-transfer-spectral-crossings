module

public import Proofs.WholeFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Tail
def gauss (t : ℝ) := exp (-(t^2))
def decay (t : ℝ) := exp (-(t^4)/4)
def shape (t : ℝ) := decay t * gauss t
def mass (K : ℝ) := K * (1 + ∫ t, gauss t)

theorem gauss_int : Integrable gauss := by
  unfold gauss
  simpa [neg_mul] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
theorem gauss_pos (t : ℝ) : 0 < gauss t := exp_pos _
theorem decay_pos (t : ℝ) : 0 < decay t := exp_pos _
theorem shape_pos (t : ℝ) : 0 < shape t := mul_pos (decay_pos _) (gauss_pos _)
theorem mass_pos (hk : 0 < K) : 0 < mass K :=
  mul_pos hk (add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun t => (gauss_pos t).le))

theorem gauss_le (t : ℝ) : gauss t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
theorem decay_le (t : ℝ) : decay t ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
  (neg_nonpos.mpr (by positivity)) (by norm_num))
theorem shape_le (t : ℝ) : shape t ≤ gauss t := mul_le_of_le_one_left (gauss_pos _).le (decay_le _)
theorem shape_le_decay (t : ℝ) : shape t ≤ decay t := mul_le_of_le_one_right (decay_pos _).le (gauss_le _)

theorem decay_mono (h : |x| ≤ |y|) : decay y ≤ decay x := by
  apply exp_le_exp.mpr
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 4)] at h₁
  linarith

section
variable {E : Type} [NormedAddCommGroup E] {f w : ℝ → E}

theorem integrable (hk : 0 < K) (hc : Continuous f) (hf : ∀ t, ‖f t‖ ≤ K*shape t) :
    Integrable f :=
  (gauss_int.const_mul K).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => (hf t).trans (mul_le_mul_of_nonneg_left (shape_le _) hk.le))

theorem mass_le (hk : 0 < K) (hc : Continuous f) (hf : ∀ t, ‖f t‖ ≤ K*shape t) :
    (∫ t, ‖f t‖) ≤ mass K := by
  apply (integral_mono (integrable hk hc hf).norm (gauss_int.const_mul K)
    (fun t => (hf t).trans (mul_le_mul_of_nonneg_left (shape_le _) hk.le))).trans
  rw [integral_const_mul,mass]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hk.le

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem tail_le (hk : 0 < K) (hc : Continuous f) (hf : ∀ t, ‖f t‖ ≤ K*shape t)
    {S : Set ℝ} (hs : MeasurableSet S) (ha : ∀ y ∈ S, |x| ≤ |y|) :
    ‖∫ t in S, f t‖ ≤ mass K * decay x := by
  have hg := gauss_int.const_mul (K*decay x)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (integrable hk hc hf).norm.integrableOn hg.integrableOn hs ?_).trans ?_)
  · intro t ht
    refine (hf t).trans ?_
    change K * (decay t * gauss t) ≤ K * decay x * gauss t
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decay_mono (ha t ht)) hk.le)
      (gauss_pos _).le
  refine (setIntegral_le_integral hg (Eventually.of_forall fun t =>
    (mul_pos (mul_pos hk (decay_pos _)) (gauss_pos t)).le)).trans ?_
  rw [integral_const_mul,mass,mul_right_comm K (1 + _)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_pos hk (decay_pos _)).le

theorem top (hk : 0 < K) (hc : Continuous w) (hd : ∀ t, HasDerivAt f (w t) t)
    (hf : ∀ t, ‖w t‖ ≤ K*shape t) : ∃ z : E, Tendsto f atTop (𝓝 z) ∧
      ∀ x ≥ (0:ℝ), ‖f x - z‖ ≤ mass K * decay x := by
  have hi := integrable hk hc hf
  let z := (∫ t in Ioi 0, w t) + f 0
  have ht : Tendsto f atTop (𝓝 z) := by
    have hh := (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
      (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id)).add_const (f 0)
    apply hh.congr'
    exact Eventually.of_forall fun t => by
      dsimp only [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi.intervalIntegrable,
        sub_add_cancel]
  refine ⟨z,ht,?_⟩
  intro x hx
  rw [norm_sub_rev,← integral_Ioi_of_hasDerivAt_of_tendsto (hd x).continuousAt.continuousWithinAt
    (fun t _ => hd t) hi.integrableOn ht]
  exact tail_le hk hc hf measurableSet_Ioi fun t h => by
    rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans (le_of_lt h))];exact le_of_lt h

theorem bot (hk : 0 < K) (hc : Continuous w) (hd : ∀ t, HasDerivAt f (w t) t)
    (hf : ∀ t, ‖w t‖ ≤ K*shape t) : ∃ z : E, Tendsto f atBot (𝓝 z) ∧
      ∀ x ≤ (0:ℝ), ‖f x - z‖ ≤ mass K * decay x := by
  have hi := integrable hk hc hf
  let z := f 0 - (∫ t in Iic 0, w t)
  have ht : Tendsto f atBot (𝓝 z) := by
    have hh := (intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn
      (show Tendsto id (atBot : Filter ℝ) atBot from tendsto_id)).const_sub (f 0)
    apply hh.congr'
    exact Eventually.of_forall fun t => by
      dsimp only [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi.intervalIntegrable,
        sub_sub_cancel]
  refine ⟨z,ht,?_⟩
  intro x hx
  rw [← integral_Iic_of_hasDerivAt_of_tendsto (hd x).continuousAt.continuousWithinAt
    (fun t _ => hd t) hi.integrableOn ht]
  exact tail_le hk hc hf measurableSet_Iic fun t h => by
    rw [abs_of_nonpos hx,abs_of_nonpos (le_trans h hx)];exact neg_le_neg h

end
end Tail
end Crossing

