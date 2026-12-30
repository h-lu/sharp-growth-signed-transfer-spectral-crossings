module

public import Proofs.InputLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows
variable {M₁ : ℝ}

namespace Terminal.data
variable (h : T.data M₁ L g F H₀)
include h

theorem input_approx (he : 0 < T.ε) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (ha : admissible m s M L ρ T.a T.b T.A)
    (hz : ‖Z - T.Ux T.b‖ ≤ exp (-(2*M*L+1)/T.ε))
    (hw : T.majorizes W) (ht : tiny T.ε ≤ 1/2) (hc : 6*(n:ℝ) ≤ C)
    (hs : C*tiny T.ε ≤ 1) : T.inputApprox Z W C := by
  have hi := h.multiplier_bound he hm hl ha hz
  have hd : Z.det ≠ 0 := by
    have hh := h.shifted_det (h.multiplier_det hi ht) (right_mem_Icc.mpr h.sep.ab)
    rwa [shifted_final] at hh
  refine ⟨hd,hi,fun _ hx => h.shifted_bound he hm ha hz hx,h.enlarged_cap hi hw,?_⟩
  intro o
  refine ⟨?_,fun _ hx => h.Q_input he hi ht hw o hx hc hs⟩
  intro i hcut
  have ht' := tiny_pos T.ε
  have hn : 0 ≤ (n:ℝ) := by positivity
  have h₁ : 4*n*tiny T.ε ≤ C*tiny T.ε := mul_le_mul_of_nonneg_right (by linarith) ht'.le
  have h₂ : 3*n*T.ε*tiny T.ε ≤ C*T.ε*tiny T.ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he.le) ht'.le
  refine ⟨?_,(h.log_input he hi ht hw o hcut).trans h₂⟩
  obtain ⟨hp,hh⟩ := h.log_measured hi ht o i
  have hm' := h.measured_pos o i
  obtain ⟨d,hb,hf⟩ := relative_of_log hp hm'
    (by linarith [mul_nonneg hn ht'.le] : n * (2*tiny T.ε) ≤ 1) hh
  change |T.measured o Z i / T.measured o (T.Ux T.b) i - 1| ≤ C*tiny T.ε
  rw [hf,mul_div_cancel_left₀ _ hm'.ne', add_sub_cancel_left]
  linarith

end Terminal.data
end Crossing

