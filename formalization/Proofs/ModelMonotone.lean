module

public import Proofs.ModelError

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

namespace Passage
theorem model_deriv (P : Passage n k) (l x : ℝ) :
    HasDerivAt (P.model l) ((1/l)⁻¹ • (x • cx P.D * P.model l x)) x := by
  have h := ((P.exterior_deriv l x).mul_const P.connector).mul_const (P.free (-l/2))
  simp only [smul_mul_assoc,mul_assoc] at h
  unfold model
  rw [one_div,inv_inv,smul_mul_assoc,smul_smul]
  simp only [mul_assoc]
  exact h

theorem model_det (hZ : P.connector.det ≠ 0) (l x : ℝ) :
    (P.model l x).det ≠ 0 := det_prod (det_prod (P.free_det _) hZ) (P.free_det _)

theorem model_level_zero (hZ : P.connector.det ≠ 0) (hl : 0 < l) (hv : v ≠ 0) :
    P.modelLevel l v x = 0 ↔ ‖act (P.model l x) v‖ = 1 := by
  have hn := norm_pos_iff.mpr (Spectral.act_nonzero (model_det hZ l x) hv)
  rw [modelLevel,mul_eq_zero,or_iff_right (by positivity : 1/l ≠ 0)]
  exact ⟨fun h => (exp_log hn).symm.trans ((congrArg exp h).trans exp_zero),fun h => by rw [h,log_one]⟩

theorem bounded.model_monotone (h : P.bounded M g) (hZ : P.connector.det ≠ 0) (hl : 0 < l)
    (hv : v ≠ 0) (hx : 0 < x₀) (hb : x₀ ≤ b) :
    ContinuousOn (P.modelLevel l v) (Icc x₀ b) ∧ StrictMonoOn (P.modelLevel l v) (Icc x₀ b) := by
  let A : Path n := fun u => u • cx P.D
  have hc : Continuous A := continuous_id.smul continuous_const
  have hi := hc.integrableOn_Icc (a := x₀) (b := b) (μ := volume)
  have ht := left_mem_Icc.mpr hb
  have hne := Spectral.act_nonzero (model_det hZ l x₀) hv
  have he : P.modelLevel l v = level A (1/l) x₀ (act (P.model l x₀) v) := by
    funext x
    rw [level,radius,← act_mul,U_classical hc (P.model_deriv l)]
    rfl
  rw [he]
  refine ⟨level_cont hb hi ht hne _,?_⟩
  intro x h₁ y h₂ hxy
  have hz (t) (ht : t ∈ Icc x₀ b) : radial (A t) (x₀*g) := by
    rw [show A t = t • cx P.D + 0 from (add_zero _).symm]
    exact h.lowerD.perturb (hx.le.trans ht.1) (by
      rw [norm_zero,add_zero];exact mul_le_mul_of_nonneg_right ht.1 h.gap_pos.le)
  exact sub_pos.mp ((mul_pos (mul_pos hx h.gap_pos) (sub_pos.mpr hxy)).trans_le
    (level_slope le_rfl hb hi ht hne (by positivity : 0 < 1/l) hz h₁ h₂ hxy.le))

theorem modelLaw.final (h : P.modelLaw l b c C) (hp : P.bounded M g)
    (hv : ‖v‖ = 1) (hv' : c ≤ ‖restrictVec v P.E‖) (hb : 1 < b)
    (ht : 1/l ≤ P.τ (1/l)) (hc : 0 < C) :
    g*(b^2-1)/2 - 2*C*P.τ (1/l) ≤ P.modelLevel l v b := by
  obtain ⟨_,⟨u,hu,huf⟩,hh⟩ := h.2.2 v hv hv'
  obtain ⟨y,hy,he⟩ := hh b (right_mem_Icc.mpr (by linarith))
  have hm := hy.2 _ le_rfl _ hu
  have hk := (hp.gamma_bounds hp.star_lt).1
  have hj := hp.anti hp.groups.last_lt hp.star_le
  have h' : g*(b^2-1)/2 ≤ P.action P.starIndex b := by
    unfold action
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ b^2-1 by nlinarith)]
  have hc' := mul_le_mul_of_nonneg_left ht hc.le
  rw [mul_one_div] at hc'
  unfold modelLevel
  linarith [(abs_le.mp he).1,(abs_le.mp huf).2]

end Passage
end Crossing
