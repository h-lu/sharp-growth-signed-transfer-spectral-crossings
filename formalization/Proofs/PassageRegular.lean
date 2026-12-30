module

public import Proofs.PassageProfile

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

theorem profile_diff (ξ : Fin k → ℝ) : Differentiable ℝ (profile ξ) :=
  fun t => (profile_analytic ξ t (mem_univ _)).differentiableAt

namespace Passage
open Tail

theorem analytic (P : Passage n k) (ε : ℝ) : AnalyticOnNhd ℝ (P.A ε) univ := by
  intro t _
  unfold A profile
  fun_prop

theorem cont_A (P : Passage n k) (ε : ℝ) : Continuous (P.A ε) :=
  continuousOn_univ.mp (P.analytic ε).continuousOn

theorem real_A (P : Passage n k) (ε x : ℝ) : realMat (P.A ε x) :=
  ((real_cx _).smul _).add ((real_cx _).smul _)

theorem field_deriv (P : Passage n k) (he : 0 < ε) (hs : 0 < P.σ) (x : ℝ) :
    HasDerivAt (P.A ε) (cx P.D +
      (deriv (profile P.ξ) (x/(P.σ*√ε)) / P.σ^2) • cx P.B) x := by
  have hp := Real.sqrt_pos.mpr he
  have h := ((profile_diff P.ξ (x/(P.σ*√ε))).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const (P.σ*√ε))).const_mul (√ε/P.σ)
  have h' := ((hasDerivAt_id' x).smul_const (cx P.D)).add (h.smul_const (cx P.B))
  rwa [one_smul,show √ε / P.σ * (deriv (profile P.ξ) (x/(P.σ*√ε)) * (1/(P.σ*√ε))) =
    deriv (profile P.ξ) (x/(P.σ*√ε))/P.σ^2 by field_simp] at h'

theorem regular_A (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hs : 0 < σ) :
    ∃ C > (0:ℝ), ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      ∀ ε, positiveTime ε → cs 0 1 C (-1) b (P.A ε) := by
  obtain ⟨K,hK,hp⟩ := profile_bound k M
  let C := max (b* |M| + 1/σ*K* |M|) (|M| + K/σ^2* |M|)
  have hb' : 0 < b := by linarith
  refine ⟨C+1,by unfold C;positivity,?_⟩
  intro P hd he ε ht
  have hσ := hd.2.2.2
  have hD := (cx_norm P.D).trans_le (hd.1.2.2.2.1.trans (le_abs_self _))
  have hB := (cx_norm P.B).trans_le (hd.2.1.trans (le_abs_self _))
  have hm (t : ℝ) : K * Tail.shape t ≤ K :=
    mul_le_of_le_one_right hK.le ((shape_le _).trans (gauss_le _))
  have hu (t) := (hp P.ξ hd.2.2.1 t).1.trans (hm t)
  have hv (t) := (hp P.ξ hd.2.2.1 t).2.trans (hm t)
  have h₁ : b* |M| + 1/σ*K* |M| ≤ C+1 :=
    (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  have h₂ : |M| + K/σ^2* |M| ≤ C+1 :=
    (le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨contDiffOn_zero.mpr (P.cont_A _).continuousOn,?_,?_⟩
  · intro j hj x hx
    have hx' : ‖x‖ ≤ b := by rw [Real.norm_eq_abs,abs_le];exact ⟨by linarith [hx.1],hx.2⟩
    rw [Nat.eq_zero_of_le_zero hj,iteratedDerivWithin_zero,A]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,norm_mul,Real.norm_of_nonneg
      (div_nonneg (sqrt_nonneg ε) hσ.le),he]
    apply le_trans _ h₁
    have hh := sqrt_le_one.mpr ht.2.le
    exact add_le_add (mul_le_mul hx' hD (norm_nonneg _) (by linarith))
      (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hh hs.le)
        (hu _) (norm_nonneg _) (by positivity)) hB (norm_nonneg _) (by positivity))
  intro x hx y hy
  rw [iteratedDerivWithin_zero,Real.rpow_one,← Real.norm_eq_abs]
  apply (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (P.field_deriv ht.1 hσ t).hasDerivWithinAt) _ hy hx
  intro t _
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_div,Real.norm_of_nonneg (sq_nonneg _),he]
  exact (add_le_add hD (mul_le_mul (div_le_div_of_nonneg_right (hv _) (sq_nonneg _))
    hB (norm_nonneg _) (by positivity))).trans h₂

end Passage
end Crossing

