module

public import Proofs.KreissMetric
public import Proofs.FrameEstimate
public import Proofs.LoopRoots
public import Proofs.Real
public import Proofs.One

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Kreiss
variable {z w : ℂ} {U V W : Mat n}

open scoped MatrixOrder ComplexOrder
open Crossing.Algebraic

theorem factor_metric (hu : metricBounds U H) : ∃ S : Mat n, U = Sᴴ * S := by
  have h : U.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hu.1
    intro x
    apply RCLike.nonneg_iff.mpr
    exact ⟨(sq_nonneg _).trans (hu.2 (WithLp.toLp 2 x)).1,hu.1.im_star_dotProduct_mulVec_self _⟩
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

theorem factor_bounds (h : metricBounds (Uᴴ*U) H) (hh : 0 ≤ H) :
    U.det ≠ 0 ∧ ‖U‖ ≤ √H ∧ ‖U⁻¹‖ ≤ 1 := by
  have hu (v : Vec n) : ‖v‖ ≤ ‖act U v‖ ∧ ‖act U v‖ ≤ √H*‖v‖ := by
    have hv := h.2 v
    rw [form_gram] at hv
    exact ⟨le_of_sq_le_sq hv.1 (norm_nonneg _),
      le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt hh];exact hv.2) (by positivity)⟩
  have hd : U.det ≠ 0 := by
    intro he
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have hv' : act U (WithLp.toLp 2 v) = 0 := congrArg (WithLp.toLp 2) he
    have hh := (hu (WithLp.toLp 2 v)).1
    rw [hv',norm_zero] at hh
    exact hv (congrArg (fun w : Vec n => w.ofLp)
      (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))))
  refine ⟨hd,norm_matrix_bound U (by positivity) (fun v => (hu v).2),
    norm_matrix_bound _ zero_le_one ?_⟩
  intro v
  rw [one_mul]
  have hv := (hu (act U⁻¹ v)).1
  rw [← act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),act_one] at hv
  exact hv

theorem dissipates_one (h : ∀ v : Vec n, inner ℝ v (act X v) ≤ r*‖v‖^2) :
    Dissipates 1 X r := by
  have he : additive 1 X = wedgeOne n X := by
    have hd := (wedgeOne n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (deriv_shift_one X)
    rw [additive_eq]
    have hh := wedge_deriv 1 X
    simp only [wedge_one_eq] at hh
    exact hh.unique hd
  intro w
  let v : Vec n := WithLp.toLp 2 fun i => w (oneIndex n i)
  have hv : liftOne v = w := by
    ext I : 1
    exact congrArg w ((oneIndex n).apply_symm_apply I)
  rw [← hv,he,wedgeOne_act,liftOne_norm]
  have hi (u : Vec n) : inner ℝ (liftOne v) (liftOne u) = inner ℝ v u := by
    rw [PiLp.inner_apply,PiLp.inner_apply,← (oneIndex n).sum_comp]
    rfl
  rw [hi]
  exact h _

theorem metric_framed [NeZero n] (hH : 0 ≤ H) (hb : √H ≤ B) (hB : 1 ≤ B)
    (hu : metricBounds U H) (hd : dissipative (X - alpha X 0 • (1:Mat n)) U) :
    framed B 1 X := by
  obtain ⟨S,rfl⟩ := factor_metric hu
  obtain ⟨hi,hs,ht⟩ := factor_bounds hu hH
  have he := mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hi)
  refine ⟨S,S⁻¹,⟨box_of_norm (hs.trans hb),box_of_norm (ht.trans hB),he⟩,dissipates_one ?_⟩
  intro v
  have hv := hd (act S⁻¹ v)
  rw [energy_form hu.1,act_mul,adjoint_inner,← act_mul S S⁻¹,he,act_one] at hv
  rw [← act_mul S, mul_sub,mul_smul_comm,mul_one,act_sub,smul_act,
    ← act_mul S S⁻¹,he,act_one,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← act_mul] at hv
  rw [sigma_one]
  linarith

end Kreiss
end Crossing
