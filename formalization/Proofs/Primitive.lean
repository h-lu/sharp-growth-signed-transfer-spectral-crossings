module

public import Crossing.Base

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section Primitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t x : ℝ} {f g : ℝ → E}

/-- Banach-valued absolute continuity from the scalar primitive of the norm.
Both orientations of every subinterval are allowed. -/
theorem primitive_ac (hf : IntervalIntegrable f volume a b) (ht : t ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ u in t..x, f u) a b := by
  have hn := hf.norm.absolutelyContinuousOnInterval_intervalIntegral ht
  rw [absolutelyContinuousOnInterval_iff] at hn ⊢
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hn ε hε
  refine ⟨δ, hδ, fun D hD hd => lt_of_le_of_lt (Finset.sum_le_sum ?_) (hb D hD hd)⟩
  intro i hi
  obtain ⟨hp, hq⟩ := hD.1 i hi
  have hp' := hf.mono_set (uIcc_subset_uIcc ht hp)
  have hq' := hf.mono_set (uIcc_subset_uIcc ht hq)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left hp' hq',
    intervalIntegral.integral_interval_sub_left hp'.norm hq'.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

variable [CompleteSpace E]

/-- Fundamental theorem using an independently specified a.e. derivative. -/
theorem ac_sub_eq_integral (hg : AbsolutelyContinuousOnInterval g a b)
    (hf : IntervalIntegrable f volume a b)
    (hd : ∀ᵐ u, u ∈ uIcc a b → HasDerivAt g (f u) u)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) :
    g x - g t = ∫ u in t..x, f u := by
  have hh := hg.sub (primitive_ac hf ht)
  have hz : ∀ᵐ u, u ∈ uIcc a b →
      HasDerivAt (g - (fun v => ∫ z in t..v, f z)) 0 u := by
    filter_upwards [hd, hf.ae_hasDerivAt_integral] with u hu hv h
    simpa using (hu h).sub (hv h t ht)
  obtain ⟨C, hC⟩ := hh.const_of_ae_hasDerivAt_zero hz
  have he := (hC x hx).trans (hC t ht).symm
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero] at he
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp he)

end Primitives


theorem smooth_ac_comp {f g : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ 1 f)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-K) K) isCompact_Icc
  exact hL.comp_absolutelyContinuousOnInterval
    (fun u hu => abs_le.mp (hK u hu)) hg

namespace Volterra

variable {a b t x : ℝ} {w : ℝ → ℝ}

/-- A two-sided weight makes a Volterra iteration contract geometrically,
even when the center is internal and the coefficient is merely integrable. -/
def weight (w : ℝ → ℝ) (t x : ℝ) : ℝ := Real.cosh (∫ u in t..x, 2 * w u)

theorem one_le_weight (w : ℝ → ℝ) (t x : ℝ) : 1 ≤ weight w t x :=
  Real.one_le_cosh _

theorem weight_cont (hw : IntervalIntegrable w volume a b) (ht : t ∈ uIcc a b) :
    ContinuousOn (weight w t) (uIcc a b) :=
  Real.continuous_cosh.comp_continuousOn (primitive_ac (hw.const_mul 2) ht).continuousOn

theorem weight_integral (hw : IntervalIntegrable w volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) :
    |∫ u in t..x, w u * weight w t u| ≤ (1 / 2) * weight w t x := by
  let p := fun v => ∫ r in t..v, 2 * w r
  have hd : ∀ᵐ u, u ∈ uIcc a b →
      HasDerivAt (Real.sinh ∘ p) (2 * (w u * weight w t u)) u := by
    filter_upwards [(hw.const_mul 2).ae_hasDerivAt_integral] with u hu h
    have hp : HasDerivAt p (2 * w u) u := hu h t ht
    change HasDerivAt _ (2 * (w u * Real.cosh (p u))) u
    rw [show 2 * (w u * Real.cosh (p u)) = Real.cosh (p u) * (2 * w u) by ring]
    exact (Real.hasDerivAt_sinh _).comp u hp
  have hp : AbsolutelyContinuousOnInterval p a b := primitive_ac (hw.const_mul 2) ht
  have he := ac_sub_eq_integral (smooth_ac_comp Real.contDiff_sinh hp)
    ((hw.mul_continuousOn (weight_cont hw ht)).const_mul 2) hd ht hx
  rw [intervalIntegral.integral_const_mul] at he
  simp only [Function.comp_apply, show p t = 0 from intervalIntegral.integral_same,
    Real.sinh_zero, sub_zero] at he
  change _ ≤ (1 / 2 : ℝ) * Real.cosh (p x)
  rw [Real.sinh_eq] at he
  rw [Real.cosh_eq, abs_le]
  constructor <;> linarith [Real.exp_pos (p x), Real.exp_pos (-p x)]

end Volterra
end Crossing

