module

public import Proofs.SpinEigen

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}
open Spin
variable {T : Mat 2}

theorem turn_smooth (T : Mat 2) (ω : ℝ) (k : ℕ) : ContDiff ℝ k (turn T ω) := by
  have h : ContDiff ℝ k (fun x => ω*x) := contDiff_const.mul contDiff_id
  exact (((R_cont k).comp h).mul contDiff_const).mul ((R_cont k).comp h.neg)

theorem pulse_smooth (ε ω : ℝ) (k : ℕ) : ContDiff ℝ k (pulse ε ω) :=
  (contDiff_const (c := ε*ω)).smul (turn_smooth core ω k)

theorem pulse_U (he : 0 < ε) (ω : ℝ) :
    U (pulse ε ω) ε 1 0 = U (field (1/ω) (3/5)) (1/ω) 1 0 := by
  let A := field (1/ω) (3/5)
  let Y := fun x => U A (1/ω) x 0
  have hd (x : ℝ) : HasDerivAt Y (ε⁻¹ • (pulse ε ω x * Y x)) x := by
    rw [pulse_eq,smul_mul_assoc,smul_smul,inv_mul_cancel_left₀ he.ne']
    simpa only [Y,A,one_div,inv_inv] using deriv_U_every (field_cont (1/ω) (3/5)) (1/ω) x 0
  have hu := U_classical (pulse_smooth ε ω 0).continuous hd 1 0
  rwa [show Y 0 = 1 from U_aa _ _ _,mul_one] at hu

theorem pulse_witness (he : 0 < ε) (hw : 0 < ω) :
    witness (pulse ε ω) basisCost ε (3/5 * (ε*ω)) := by
  have hc := (pulse_smooth ε ω 0).continuous
  refine ⟨hc,fun x => ⟨pulse_real _ _ _,pulse_imaginary _ _ _⟩,?_⟩
  intro j hj
  have hj' : j = 1 := by have := hj.1; have := hj.2; omega
  subst j
  apply le_trans _ (Sharp.level_le_growth hc le_rfl he zero_le_one)
  have hh := field_level (show 0 < 1/ω by positivity) (3/5)
  rw [level,radius,pulse_U he]
  rw [level,radius] at hh
  nth_rw 1 [← hh]
  field_simp
  exact le_rfl

end Frozen
end Crossing
