module

public import Proofs.Oscillation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Variation
open Real
variable {k : ℕ} {s M L a b d : ℝ} {f g : ℝ → ℂ}

def speed (k : ℕ) (d : ℝ) (f g : ℝ → ℂ) (z : ℝ) :=
  ‖g z‖ / (d + ‖f z‖^(1/(k:ℝ)))

theorem speed_cont (k : ℕ) (hd : 0 < d) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (speed k d f g) (Icc a b) :=
  hg.norm.div (continuousOn_const.add
    (hf.norm.rpow_const (fun _ _ => Or.inr (by positivity)))) (fun _ _ => by positivity)

theorem speed_nonneg (k : ℕ) (hd : 0 < d) (f g : ℝ → ℂ) (x : ℝ) :
    0 ≤ speed k d f g x := by unfold speed; positivity

theorem part_bound (k : ℕ) (hd : 0 < d) (x y : ℂ) (p : ℂ →L[ℝ] ℝ)
    (hp : ∀ z, |p z| ≤ ‖z‖) :
    |p y| / (d + ‖x‖^(1/(k:ℝ))) ≤ weight k d (p x) * |p y| := by
  rw [weight,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (add_le_add_right (rpow_le_rpow (abs_nonneg _) (hp _) (by positivity)) _)

theorem speed_bound (k : ℕ) (hd : 0 < d) (f g : ℝ → ℂ) (x : ℝ) :
    speed k d f g x ≤ density k d (Complex.reCLM ∘ f) (Complex.reCLM ∘ g) x +
      density k d (Complex.imCLM ∘ f) (Complex.imCLM ∘ g) x := by
  unfold speed
  apply (div_le_div_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _)
    (by positivity : 0 ≤ d + ‖f x‖^(1/(k:ℝ)))).trans
  rw [add_div]
  exact add_le_add (part_bound k hd _ _ Complex.reCLM Complex.abs_re_le_norm)
    (part_bound k hd _ _ Complex.imCLM Complex.abs_im_le_norm)

theorem complex_variation (hk : 0 < k) (hs : 1 < s) (hd : 0 < d)
    (hM : 0 ≤ M) (hab : a ≤ b) (hl : b-a ≤ L)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z)
    (h1 : ∀ z ∈ Icc a b, ‖g z‖ ≤ M)
    (h2 : ∀ z ∈ Icc a b, ∀ u ∈ Icc a b, ‖g z - g u‖ ≤ M*|z-u|^(s-1)) :
    (∫ z in a..b, speed k d f g z) ≤ 2 * constant s M L * factor k s d := by
  let D := fun p : ℂ →L[ℝ] ℝ => density k d (p ∘ f) (p ∘ g)
  have hi : ∀ p, IntervalIntegrable (D p) volume a b := by
    intro p
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (density_cont k hd (p.continuous.comp_continuousOn hf)
        (p.continuous.comp_continuousOn hg)).integrableOn_Icc
  have hb : ∀ p : ℂ →L[ℝ] ℝ, (∀ z, |p z| ≤ ‖z‖) →
      (∫ z in a..b, D p z) ≤ constant s M L * factor k s d := by
    intro p hp
    apply real_variation hk hs hd hM hab hl
      (p.continuous.comp_continuousOn hf) (p.continuous.comp_continuousOn hg)
      (fun z hz => p.hasFDerivAt.comp_hasDerivAt z (hfg z hz))
      (fun z hz => (hp _).trans (h1 _ hz))
    intro z hz y hy
    rw [Function.comp_apply,Function.comp_apply,← map_sub]
    exact (hp _).trans (h2 z hz y hy)
  have hv := hi Complex.reCLM
  have hw := hi Complex.imCLM
  apply (intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (speed_cont k hd hf hg).integrableOn_Icc)
    (hv.add hw) (fun x _ => speed_bound k hd f g x)).trans
  rw [intervalIntegral.integral_add hv hw,mul_assoc,two_mul]
  exact add_le_add (hb _ Complex.abs_re_le_norm) (hb _ Complex.abs_im_le_norm)

end Variation

namespace Support
open Variation

theorem variation (k : ℕ) (s M L : ℝ) (hk : 2 ≤ k) (hs : s ∈ Ioc 1 2) :
    ∃ C > (0 : ℝ), ∀ (a b d : ℝ) (f : ℝ → ℂ), a ≤ b → b-a ≤ L →
      cs 1 (s-1) M a b f → d ∈ Ioc (0 : ℝ) 1 →
      (∫ x in a..b, ‖derivWithin f (Icc a b) x‖ / (d + ‖f x‖^(1/(k : ℝ)))) ≤
        C * (1 + d^((k : ℝ)-1-k/s)) := by
  have hs' := zero_lt_one.trans hs.1
  refine ⟨2 * constant s |M| |L|,mul_pos (by norm_num)
    (constant_pos hs' (abs_nonneg _) (abs_nonneg _)),?_⟩
  intro a b d f hab hl hf hd
  rcases hab.eq_or_lt with h|hab
  · subst b
    rw [intervalIntegral.integral_same]
    exact mul_nonneg (mul_pos (by norm_num)
      (constant_pos hs' (abs_nonneg _) (abs_nonneg _))).le (factor_pos k s hd.1).le
  have hc : ContDiffOn ℝ 1 f (Icc a b) := hf.1
  apply complex_variation (by omega : 0 < k) hs.1 hd.1 (abs_nonneg M) hab.le
    (hl.trans (le_abs_self _)) hc.continuousOn (hc.continuousOn_derivWithin
      (uniqueDiffOn_Icc hab) le_rfl)
  · intro z hz
    exact ((hc.differentiableOn one_ne_zero z (Ioo_subset_Icc_self hz)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hz.1 hz.2)
  · intro z hz
    simpa only [iteratedDerivWithin_one] using (hf.2.1 1 le_rfl z hz).trans (le_abs_self M)
  · intro z hz u hu
    simpa only [iteratedDerivWithin_one] using (hf.2.2 z hz u hu).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))

end Support
end Crossing
