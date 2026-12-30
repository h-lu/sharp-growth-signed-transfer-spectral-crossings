module

public import Proofs.Stationary

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Variation
open Real
variable {k : ℕ} {s M L a b d r x y z u v C D : ℝ}
  {f g w : ℝ → ℝ}

theorem oscillation (hs : 1 < s) (hM : 0 ≤ M) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hfg : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z)
    (h1 : ∀ z ∈ Ioo a b, |g z| ≤ M)
    (h2 : ∀ z ∈ Ioo a b, |g z - g a| ≤ M*|z-a|^(s-1)) :
    |f b-f a| ≤ M*(b-a) ∧
    (g a = 0 → area s |f b-f a| ≤ area s M * (b-a)) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hab hf hfg
  have hl := sub_pos.mpr hab
  have heq : |f b-f a| = |g z| * (b-a) := by
    rw [he,abs_div,abs_of_pos hl,div_mul_cancel₀ _ hl.ne']
  have h := heq.trans_le (mul_le_mul_of_nonneg_right (h1 z hz) hl.le)
  refine ⟨h,fun h0 => ?_⟩
  have hg := h2 z hz
  rw [h0,sub_zero,abs_of_pos (sub_pos.mpr hz.1)] at hg
  have hu : |f b-f a| ≤ M*(b-a)^s := by
    rw [heq,show (b-a)^s = (b-a)^(s-1)*(b-a) by rw [rpow_sub_one hl.ne',div_mul_cancel₀ _ hl.ne'],← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (sub_nonneg.mpr hz.1.le) (sub_le_sub hz.2.le le_rfl)
        (sub_nonneg.mpr hs.le)) hM)) hl.le
  have hs' := zero_lt_one.trans hs
  have hr := rpow_le_rpow (abs_nonneg _) hu (by positivity : 0 ≤ 1/s)
  rw [mul_rpow hM (by positivity),← rpow_mul hl.le,mul_one_div_cancel hs'.ne',rpow_one] at hr
  rw [area,area,add_mul,mul_assoc s]
  exact add_le_add h (mul_le_mul_of_nonneg_left hr hs'.le)

def constant (s M L : ℝ) := 2 * area s (M*L) + (2 * area s M + 2)*L + 1

theorem constant_pos (hs : 0 < s) (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 < constant s M L := by
  unfold constant area
  positivity

theorem real_variation (hk : 0 < k) (hs : 1 < s) (hd : 0 < d)
    (hM : 0 ≤ M) (hab : a ≤ b) (hl : b-a ≤ L)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z)
    (h1 : ∀ z ∈ Icc a b, |g z| ≤ M)
    (h2 : ∀ z ∈ Icc a b, ∀ u ∈ Icc a b, |g z - g u| ≤ M*|z-u|^(s-1)) :
    (∫ z in a..b, density k d f g z) ≤ constant s M L * factor k s d := by
  have hs' := zero_lt_one.trans hs
  have hL := (sub_nonneg.mpr hab).trans hl
  have hp := factor_pos k s hd
  have ha := area_nonneg hs' hM
  let F := factor k s d
  let C := 2 * F * area s M + 1
  let D := 2 * F * area s (M*L)
  have hc : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (by unfold F; positivity) ha) zero_lt_one
  have hD : 0 ≤ D := mul_nonneg (by unfold F; positivity) (area_nonneg hs' (by positivity))
  apply (stationary_bound hab hg (density_cont k hd hf hg)
    (fun u _ h => by simp [density,h]) hc hD ?_).trans
  · have hx := mul_le_mul_of_nonneg_left hl (show 0 ≤ C+1 by positivity)
    have hy := mul_le_mul_of_nonneg_right (factor_one k s hd) hL
    unfold C F at hx
    unfold D C F constant
    linarith
  intro u v hu huv hv hn
  have hm := Icc_subset_Icc hu hv
  have hfi : ∀ z ∈ Ioo u v, HasDerivAt f (g z) z :=
    fun z hz => hfg z ⟨hu.trans_lt hz.1,hz.2.trans_le hv⟩
  have h := weighted_piece hk hs hd huv.le (hf.mono hm) (hg.mono hm) hfi hn
  have hmu := hm (left_mem_Icc.mpr huv.le)
  obtain ⟨h₁,h₂⟩ := oscillation hs hM huv (hf.mono hm) hfi
    (fun z hz => h1 z (hm (Ioo_subset_Icc_self hz)))
    (fun z hz => h2 z (hm (Ioo_subset_Icc_self hz)) u hmu)
  constructor
  · exact h.trans (mul_le_mul_of_nonneg_left (area_mono hs' (abs_nonneg _)
      (h₁.trans (mul_le_mul_of_nonneg_left ((sub_le_sub hv hu).trans hl) hM))) (by positivity))
  · intro h0
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (h₂ h0) (by positivity : 0 ≤ 2*factor k s d)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr huv.le)

end Variation
end Crossing
