module

public import Proofs.ChannelSum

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
variable {ω : ℝ}

theorem sq_error {u v : Vec n} (h : ‖u-v‖ ≤ C*exp (-c*l^2))
    (hu : ‖u‖ ≤ exp (K*l)) (hh : C*exp (-c*l^2) ≤ 1) (hk : 0 ≤ K)
    (hl : 0 < l) (hc : 0 < c) (hlarge : 2*K/c ≤ l) :
    |‖u‖^2-‖v‖^2| ≤ 3*C*exp (-(c/2)*l^2) := by
  have h₁ := (abs_le.mp ((abs_norm_sub_norm_le u v).trans (h.trans hh))).1
  have hv : ‖u‖+‖v‖ ≤ 3*exp (K*l) := by
    linarith [one_le_exp (by positivity : 0 ≤ K*l)]
  have hK := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlarge) hl.le
  have he : K*l + -c*l^2 ≤ -(c/2)*l^2 := by linarith
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply le_trans (mul_le_mul hv ((abs_norm_sub_norm_le u v).trans h) (abs_nonneg _) (by positivity))
  have hC := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (exp_pos _)
  convert mul_le_mul_of_nonneg_left (exp_monotone he) (show 0 ≤ 3*C by positivity) using 1
  rw [exp_add]
  ring

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem rotation_sum (hr : P.rotating ω) (hv : supported P.E v) (l x : ℝ) :
    P.rotationSum ω l x v = ‖act (P.model l x) v‖^2 := by
  rw [rotationSum,hp.model_sq hr hv,turn_exp (hp.first_pair hr.1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [channel,norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow,← exp_nat_mul]
  push_cast
  ring_nf

theorem rotation_error (hb : 1 < b) (hr : P.rotating ω) (hx : 0 < x₀) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ᶠ l in atTop,
      ∀ x ∈ Icc x₀ b, ∀ v : Vec n, ‖v‖ = 1 → supported P.E v →
        |‖act (P.exact l x) v‖^2 - P.rotationSum ω l x v| ≤ C*exp (-c*l^2) := by
  obtain ⟨C,c,hC,hc,_,ha⟩ := passageApproximation n k M g b x₀ P.σ hb hx hp.2.2.2
  let K := (b*|M|+1)*(b+1)
  have hb' : 0 < b := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨3*C,c/2,by positivity,half_pos hc,?_⟩
  filter_upwards [ha,pert_small n k M g hp.2.2.2 one_pos,eventually_gt_atTop (0:ℝ),
    (gaussian_zero hc C).eventually_le_const one_pos,eventually_ge_atTop (2*K/c)]
    with l ha he hl hs ht x hxi v hv hE
  rw [hp.rotation_sum hr hE]
  apply sq_error ((ha _ hp rfl _ hxi).abs_vector hv) _ hs hK hl hc ht
  apply le_trans (norm_act_le _ _)
  rw [hv,mul_one,exact]
  have h : x ∈ Icc (-1:ℝ) b := ⟨by linarith [hxi.1],hxi.2⟩
  apply (coarse_U (one_div_pos.mpr hl) (by positivity)
    (P.cont_A _).integrableOn_Icc (hp.field_cap hb (he _ hp rfl))
    (by linarith : b-(-1) ≤ b+1) (left_mem_Icc.mpr (by linarith)) h).trans_eq
  rw [div_div_eq_mul_div,div_one]

end bounded
end Passage
end Crossing
