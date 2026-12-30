module

public import Proofs.HeadTrace

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Matrix Real
namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem Dpos (i : ℕ) (hx : x ∈ Icc T.c T.b) : 0 < T.Dvol i x :=
  norm_pos_iff.mpr ((T.G.head_stable i).invert (h.Vdiag hx) (h.Vdet hx)).1

theorem chiPos (hi : i < T.G.last) (hx : x ∈ Icc T.c T.b) : 0 < T.χ i x :=
  Groups.ratio_pos h.sep.groups hi (h.Vdiag hx) (h.Vdet hx)

theorem logD (i : ℕ) (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc T.c T.b) :
    log (T.Dvol i x / T.Dvol i t) =
      (∫ y in t..x, traceRows (T.G.headRows i) ((T.Λ + T.errorPath) y)) / T.ε := by
  let I := T.G.headRows i
  let D := T.Λ + T.errorPath
  let B := fun y => takeMat I (D y)
  have hb : ContinuousOn B (Icc T.c T.b) := (takeMat I).continuous.comp_continuousOn h.cont
  have hc := cont_int hb h.sep.cb.le
  have hs : T.G.stableRows I := T.G.head_stable i
  have he : takeMat I (T.V x * (T.V t)⁻¹) = U B T.ε x t := by
    rw [h.Vratio ht hx]
    exact flow_map (takeMat I) (takeMat_one I) h.cont hb
      (fun y hy => hs.mul (h.diag hy)) ht hx _
  have hh := det_U h.sep.cb.le hc (iw ht) (iw hx) T.ε
  rw [← he,det_takeMat,hs.left (h.Vdiag hx),← (hs.invert (h.Vdiag ht) (h.Vdet ht)).2,
    Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at hh
  have h₁ := congrArg norm hh
  rw [norm_mul,norm_inv,← div_eq_mul_inv,Complex.norm_exp,Complex.div_ofReal_re] at h₁
  change T.Dvol i x / T.Dvol i t = _ at h₁
  rw [h₁,Real.log_exp,← S_top (hc.mono_set (uIcc_subset_uIcc (iw ht) (iw hx)))]
  simp only [S,B,sigma_top,trace_take]
  rfl

theorem logD_exact (he : 0 < T.ε) (hi : i < T.G.count) (ht : t ∈ Icc T.c T.b)
    (hx : x ∈ Icc T.c T.b) :
    log (T.Dvol i x / T.Dvol i t) =
    S T.A (T.G.q i) x t / T.ε - (∫ y in t..x, T.leadingTrace i y) -
      (∫ y in t..x, T.remainderTrace i y) := by
  have hm : uIcc t x ⊆ Icc T.c T.b := by
    simpa only [uIcc_of_le h.sep.cb.le] using uIcc_subset_uIcc (iw ht) (iw hx)
  have h₁ : IntervalIntegrable (T.leadingTrace i) volume t x :=
    ((h.leading_cont i).mono hm).intervalIntegrable
  have h₂ : IntervalIntegrable (T.remainderTrace i) volume t x :=
    ((h.rem_cont i).mono hm).intervalIntegrable
  have h₃ : IntervalIntegrable (fun y => sigma (T.G.q i) (T.A y)) volume t x :=
    (((continuous_sigma n _).comp_continuousOn h.sep.smooth.continuousOn).mono hm).intervalIntegrable
  rw [h.logD i ht hx,intervalIntegral.integral_congr (fun y hy => h.flow_trace hi (hm hy)),
    intervalIntegral.integral_add h₃ ((h₁.add h₂).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add h₁ h₂,S]
  field_simp
  ring

def traceCost (n : ℕ) (F L H : ℝ) := n * (F*F) * |L| * (1+|H|)

omit h in
theorem traceCost_nonneg (n : ℕ) (F L H : ℝ) : 0 ≤ traceCost n F L H := by
  unfold traceCost
  have : 0 ≤ F*F := mul_self_nonneg _
  positivity

theorem rem_bound (he : 0 < T.ε) (i : ℕ) (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc t T.b) :
    |∫ y in t..x, T.remainderTrace i y| ≤ traceCost n F L H₀ * T.ε := by
  have hl : |x-t| ≤ |L| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact ((sub_le_sub hx.2 ht.1).trans h.sep.length').trans (le_abs_self _)
  have hf := mul_self_nonneg F
  rw [← Real.norm_eq_abs]
  have hb : ∀ y ∈ uIoc t x, ‖T.remainderTrace i y‖ ≤ n * (F*F * ((1+|H₀|)*T.ε)) := by
    intro y hy
    rw [uIoc_of_le hx.1] at hy
    have h' : y ∈ Icc T.c T.b := ⟨ht.1.trans hy.1.le,hy.2.trans hx.2⟩
    rw [Real.norm_eq_abs]
    apply (traceRows_bound _ _).trans
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (h.frame.normD h')
      ((h.Kbound h').trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left one_pos.le)) he.le))
      (norm_nonneg _) hf)) (by positivity)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by unfold traceCost;ring))


theorem leading_bound (i : ℕ) (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc t T.b) :
    |∫ y in t..x, T.leadingTrace i y| ≤ traceCost n F L H₀ := by
  have hl : |x-t| ≤ |L| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact ((sub_le_sub hx.2 ht.1).trans h.sep.length').trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  have hb : ∀ y ∈ uIoc t x, ‖T.leadingTrace i y‖ ≤ n * (F*F) := by
    intro y hy
    rw [uIoc_of_le hx.1] at hy
    rw [leading_eq,Real.norm_eq_abs]
    exact (traceRows_bound _ _).trans (mul_le_mul_of_nonneg_left
      (h.frame.normD ⟨ht.1.trans hy.1.le,hy.2.trans hx.2⟩) (by positivity))
  have hf := mul_self_nonneg F
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))))

theorem logD_error (he : 0 < T.ε) (hi : i < T.G.count) (hx : x ∈ Icc T.c T.b) :
    |log (T.Dvol i x) - (S T.A (T.G.q i) x T.c / T.ε -
      (∫ y in T.c..x, T.leadingTrace i y))| ≤ traceCost n F L H₀ * T.ε := by
  have hc := left_mem_Icc.mpr h.sep.cb.le
  have hh := h.logD_exact he hi hc hx
  have h₁ : T.Dvol i T.c = 1 := by
    rw [Dvol,Groups.Dvol,h.eqs.2.2.1,rect_unit,det_one,norm_one]
  rw [h₁,div_one] at hh
  rw [hh,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact h.rem_bound he i hc hx

theorem selected (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (i : ℕ) :
    T.measured .selected (T.Ux T.b) i =
      T.Dvol i T.b * prefixVolume T.X (T.G.headRows i) := by
  have hb := right_mem_Icc.mpr h.sep.cb.le
  rw [measured,h.factor he hs hb, B,Matrix.mul_assoc (T.P T.b),
    Matrix.mul_assoc (T.P T.b),Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.mpr (h.frame.det hb)),Matrix.mul_assoc,
    h.end_lower.prefix h.sep.groups,(Groups.lower_of_diag (h.Vdiag hb)).prefix]
  rfl

end Terminal.data
end Crossing

