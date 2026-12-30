module

public import Proofs.Control
public import Proofs.Cuts

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Partition
open Cluster Adapt Variation Real
variable {n m i : ℕ} {s M L ρ d a b x y t ε δ C : ℝ} {A : Path n}
  {P : Mesh} {f c : Mat n → ℂ}

def velocity (A : Path n) (a b : ℝ) (x : ℝ) := derivWithin A (Icc a b) x
def tangent (A : Path n) (a b : ℝ) (x : ℝ) := (A x, velocity A a b x)
def lifted (f : Mat n → ℂ) (p : Mat n × Mat n) := fderiv ℝ f p.1 p.2

theorem lift_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (lifted f) :=
  ((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).comp contDiff_fst).clm_apply contDiff_snd

theorem first (h : regular s M a b A) (hs : 1 < s) : cs 1 (s-1) M a b A := by
  rwa [regular,ite_eq_right hs.not_ge] at h

theorem vel_bound (h : regular s M a b A) (hs : 1 < s) (hx : x ∈ Icc a b) :
    ‖velocity A a b x‖ ≤ M := by
  simpa only [velocity,iteratedDerivWithin_one] using (first h hs).2.1 1 le_rfl _ hx

theorem vel_deriv (h : regular s M a b A) (hs : 1 < s) (hx : x ∈ Ioo a b) :
    HasDerivAt A (velocity A a b x) x :=
  (((first h hs).1.differentiableOn (by simp) _ (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem tangent_bound (h : regular s M a b A) (hs : 1 < s) (hx : x ∈ Icc a b) :
    ‖tangent A a b x‖ ≤ M := max_le (h.bound _ hx) (vel_bound h hs hx)

theorem vel_cont (hab : a < b) (h : regular s M a b A) (hs : 1 < s) :
    ContinuousOn (velocity A a b) (Icc a b) :=
  (first h hs).1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)

theorem tangent_cont (hab : a < b) (h : regular s M a b A) (hs : 1 < s) :
    ContinuousOn (tangent A a b) (Icc a b) :=
  h.continuous.prodMk (vel_cont hab h hs)

theorem lip (h : regular s M a b A) (hs : 1 < s) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖A x-A y‖ ≤ M*|x-y| := by
  simpa only [min_eq_right hs.le,rpow_one] using h.modulus hx hy

theorem dist_unify (hs : s ∈ Ioc 1 2) (hd : 0 ≤ d) (hl : d ≤ L) :
    d ≤ (1+L)*d^(s-1) := by
  rcases hd.eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg (by linarith) (rpow_nonneg hd _))
  rcases le_total d 1 with h'|h'
  · have hh := rpow_le_rpow_of_exponent_ge h h' (by linarith [hs.2] : s-1 ≤ 1)
    rw [rpow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  exact (hl.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_mul_of_one_le_right (by linarith) (one_le_rpow h' (sub_nonneg.mpr hs.1.le)))

theorem tangent_modulus (h : regular s M a b A) (hs : s ∈ Ioc 1 2)
    (hM : 0 ≤ M) (hl : b-a ≤ L) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖tangent A a b x - tangent A a b y‖ ≤ M*(1+L)*|x-y|^(s-1) := by
  have hd : |x-y| ≤ L := (abs_le.mpr ⟨by linarith [hy.2,hx.1],sub_le_sub hx.2 hy.1⟩ :
    |x-y| ≤ b-a).trans hl
  apply max_le
  · rw [mul_assoc]
    exact (lip h hs.1 hx hy).trans
      (mul_le_mul_of_nonneg_left (dist_unify hs (abs_nonneg _) hd) hM)
  · have hv := (first h hs.1).2.2 _ hx _ hy
    rw [iteratedDerivWithin_one] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM
      (le_add_of_nonneg_right ((abs_nonneg _).trans hd))) (by positivity))


def derivative (f : Mat n → ℂ) (A : Path n) (a b : ℝ) := lifted f ∘ tangent A a b

theorem deriv_cont (hf : ContDiff ℝ 2 f) (hab : a < b) (h : regular s M a b A)
    (hs : 1 < s) : ContinuousOn (derivative f A a b) (Icc a b) :=
  (lift_smooth hf).continuous.comp_continuousOn (tangent_cont hab h hs)

theorem compose_deriv (hf : ContDiff ℝ 2 f) (h : regular s M a b A)
    (hs : 1 < s) (hz : x ∈ Ioo a b) :
    HasDerivAt (f ∘ A) (derivative f A a b x) x :=
  (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x (vel_deriv h hs hz)

def termSpeed (m : ℕ) (A : Path n) (a b d : ℝ) (c : Mat n → ℂ) : ℝ → ℝ :=
  speed m d (scalar c ∘ A) (derivative (scalar c) A a b)

theorem speed_integrable (m : ℕ) (hc : ContDiff ℝ 2 c) (h : regular s M a b A)
    (hs : 1 < s) (hab : a < b) (hd : 0 < d) :
    IntervalIntegrable (termSpeed m A a b d c) volume a b := by
  have hf := scalar_smooth hc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (speed_cont m hd
    (hf.continuous.comp_continuousOn h.continuous) (deriv_cont hf hab h hs)).integrableOn_Icc

theorem speed_cost (hc : ContDiff ℝ 2 c) (hm : 1 < m) (hs : s ∈ Ioc 1 2)
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ (A : Path n) (a b d : ℝ), regular s M a b A → a < b → b-a ≤ L →
      0 < d → (∫ z in a..b, termSpeed m A a b d c z) ≤ C*factor m s d := by
  have hf := scalar_smooth hc
  obtain ⟨J,hJ,hl⟩ := lipschitz M (lift_smooth hf)
  obtain ⟨H,hH⟩ := (isCompact_closedBall (0:Mat n × Mat n) M).exists_bound_of_continuousOn
    (lift_smooth hf).continuous.continuousOn
  let N := max H (J*(M*(1+L)))
  have hN : 0 ≤ N := le_max_of_le_right (by positivity)
  refine ⟨2*constant s N L,mul_pos (by norm_num)
    (constant_pos (zero_lt_one.trans hs.1) hN hL),?_⟩
  intro A a b d h hab hlen hd
  apply complex_variation (zero_lt_one.trans hm) hs.1 hd hN hab.le hlen
    (hf.continuous.comp_continuousOn h.continuous) (deriv_cont hf hab h hs.1)
    (fun _ hz => compose_deriv hf h hs.1 hz)
  · intro z hz
    exact (hH (tangent A a b z) (by
      simpa [Metric.mem_closedBall] using tangent_bound h hs.1 hz)).trans (le_max_left _ _)
  intro z hz u hu
  exact (hl _ _ (tangent_bound h hs.1 hz) (tangent_bound h hs.1 hu)).trans
    ((mul_le_mul_of_nonneg_left (tangent_modulus h hs hM hlen hz hu) hJ.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Partition
end Crossing
