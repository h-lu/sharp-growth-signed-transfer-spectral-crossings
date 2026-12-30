module

public import Proofs.Poisson

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section Scales
variable {m : ℕ} {s ε : ℝ}

theorem theta_pos (hm : 1 ≤ m) (hs : 0 < s) : 0 < theta m s := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold theta
  split <;> positivity

theorem scale_pos (m : ℕ) (s : ℝ) (he : 0 < ε) : 0 < scale m s ε :=
  Real.rpow_pos_of_pos he _

theorem scale_tends (hm : 1 ≤ m) (hs : 0 < s) :
    Tendsto (scale m s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := theta_pos hm hs
  unfold scale
  simpa only [Real.zero_rpow h.ne'] using
    (((Real.continuous_rpow_const h.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))

theorem eps_log_tends :
    Tendsto (fun ε : ℝ => ε * Real.log (1/ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [one_div, Real.log_inv, mul_neg, zero_mul, neg_zero] using
    ((Real.continuous_mul_log.tendsto 0).neg.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))

theorem log_inv_tends : Tendsto (fun ε : ℝ => Real.log (1/ε)) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [Function.comp_def, one_div, Real.log_inv] using (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

theorem near_pos : nearZero (fun ε => 0 < ε) := self_mem_nhdsWithin

theorem eps_tends : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

end Scales

namespace ScalarExample

theorem factorial_log (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.factorial_le_pow n

theorem necessary_cost {m N : ℕ} {ε K : ℝ} (hm : 1 ≤ m) (he : 0 < ε)
    (P : Mesh) (hp : 1 ≤ P.mass / ε)
    (ht : tailError P (ramp m) ε 1 N 1 0 ≤ Real.exp (-K/ε)) :
    K ≤ P.mass + ε * ((↑(N+1) : ℝ) * Real.log (↑(N+1) : ℝ)) := by
  rw [ramp_error hm] at ht
  have hfirst := (mul_le_mul_of_nonneg_left (first_omitted hp N) (Real.exp_pos _).le).trans ht
  have hl := Real.log_le_log (by positivity) hfirst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_inv, neg_div] at hl
  have hcost : K/ε ≤ P.mass/ε + Real.log ((N+1).factorial : ℝ) := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (hcost.trans
    (add_le_add_right (factorial_log (N+1)) _)) he.le
  rw [mul_div_cancel₀ _ he.ne', mul_add, mul_div_cancel₀ _ he.ne'] at h₂
  exact h₂

theorem degree_from_cost {ε c K μ : ℝ} {N : ℕ} (he : 0 < ε)
    (hL : 1 ≤ Real.log (1/ε)) (hε : ε * Real.log (1/ε) < c)
    (hc : c ≤ 1/2) (hc' : c ≤ K/4) (hμ : 2*μ ≤ K)
    (hcost : K ≤ μ + ε * ((↑(N+1) : ℝ) * Real.log (↑(N+1) : ℝ))) :
    c / (ε * Real.log (1/ε)) ≤ (N : ℝ) := by
  have hL0 : 0 < Real.log (1/ε) := by linarith
  rw [div_le_iff₀ (by positivity)]
  by_contra! h
  have h₁ : ε * ((↑(N+1) : ℝ) * Real.log (1/ε)) < 2*c := by
    rw [Nat.cast_add_one]
    linarith
  have h₂ : (↑(N+1) : ℝ) ≤ 1/ε := by
    rw [le_div_iff₀ he]
    nlinarith [mul_nonneg (show 0 ≤ ε * (↑(N+1) : ℝ) by positivity) (sub_nonneg.mpr hL)]
  have h₃ := Real.log_le_log (by positivity) h₂
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity :
    0 ≤ (↑(N+1) : ℝ))) he.le
  linarith


theorem insertion_large {P : Mesh} {B d ε : ℝ}
    (hp : P.onInterval 0 1) (he : 0 < ε) (hd : B*d < 1/2)
    (hc : (P.cells : ℝ) ≤ B*d/ε) : 1 ≤ P.mass/ε := by
  rw [le_div_iff₀ he, one_mul]
  by_contra! h
  have h₁ := Mesh.mass_lower hp
  have h₂ := (le_div_iff₀ he).mp hc
  linarith [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) P.cells)]

end ScalarExample

open ScalarExample

theorem degreeNecessary (m : ℕ) (s K B : ℝ) (hm : 2 ≤ m) (hs : s ∈ Ioc 0 2)
    (hK : 0 < K) (hB : 0 < B) :
    ∃ c > (0 : ℝ), ∀ P : ℝ → Mesh,
      (nearZero fun ε => (P ε).onInterval 0 1 ∧ (↑(P ε).cells : ℝ) ≤ B*scale m s ε/ε) →
      (∀ δ > (0 : ℝ), nearZero fun ε => (P ε).fine δ) →
      nearZero fun ε => ∀ N : ℕ,
        tailError (P ε) (fun x => x • (1 : Mat m)) ε 1 N 1 0 ≤ Real.exp (-K/ε) →
        c / (ε * Real.log (1/ε)) ≤ (N : ℝ) := by
  let c := min (K/4) (1/2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro P h₁ h₂
  have hm' : 1 ≤ m := by omega
  have hd := (scale_tends hm' hs.1).const_mul B
  rw [mul_zero] at hd
  unfold nearZero at h₁ ⊢
  filter_upwards [h₁, h₂ K hK, near_pos, hd.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    eps_log_tends.eventually_lt_const hc, log_inv_tends.eventually (eventually_ge_atTop 1)]
    with ε hP hf he hdε hε hL N ht
  have hmass := insertion_large hP.1 he hdε hP.2
  exact degree_from_cost he hL hε (min_le_right _ _) (min_le_left _ _)
    (Mesh.mass_upper hP.1 hf) (necessary_cost hm' he _ hmass ht)

end Crossing

