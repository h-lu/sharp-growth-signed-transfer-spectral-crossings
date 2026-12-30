module

public import Proofs.SpinGrowth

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

def bracket (T : Mat 2) := Spin.J * T - T * Spin.J

def jet : ℕ → Mat 2
  | 0 => core
  | k+1 => bracket (jet k)

def freqCost := 2*rotationCost
def amplitude := rotationCost^2*(1+‖core‖)

theorem freqCost_two : 2 ≤ freqCost := by unfold freqCost rotationCost;linarith [norm_nonneg Spin.J]
theorem amplitude_pos : 0 < amplitude := by have := rotationCost_pos;unfold amplitude;positivity

theorem jet_le (k : ℕ) : ‖jet k‖ ≤ freqCost^k*(1+‖core‖) := by
  have hf : 0 < freqCost := by linarith [freqCost_two]
  induction k with
  | zero => simp [jet]
  | succ k ih =>
    rw [jet,bracket,pow_succ',mul_assoc]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [mul_comm ‖jet k‖,← two_mul,← mul_assoc]
    exact mul_le_mul (by unfold freqCost rotationCost;linarith) ih (norm_nonneg _) hf.le

theorem turn_deriv (T : Mat 2) (ω x : ℝ) :
    HasDerivAt (turn T ω) (ω • turn (bracket T) ω x) x := by
  have hf : HasDerivAt (fun t => ω*t) ω x := by simpa using (hasDerivAt_id' x).const_mul ω
  have hg := (deriv_R (ω*x)).scomp x hf
  have hh := (deriv_R (-(ω*x))).scomp x hf.neg
  convert (hg.mul_const T).mul hh using 1
  · rfl
  simp only [turn,bracket,Function.comp_apply,Pi.neg_apply,mul_sub,sub_mul,
    smul_mul_assoc,mul_smul_comm,neg_smul,mul_neg,smul_sub,← Spin.R_comm (ω*x)]
  simp only [mul_assoc,sub_eq_add_neg]

theorem pulse_jet (ε ω : ℝ) (k : ℕ) :
    iteratedDeriv k (pulse ε ω) = fun x => (ε*ω*ω^k) • turn (jet k) ω x := by
  induction k with
  | zero => simp [jet];rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have hh := ((turn_deriv (jet k) ω x).const_smul (ε*ω*ω^k)).deriv
    rw [smul_smul,mul_assoc (ε*ω),← pow_succ] at hh
    exact hh

theorem pulse_bound (he : 0 < ε) (hw : 0 < ω) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (pulse ε ω) x‖ ≤ amplitude * (ε*ω) * (freqCost * ω)^k := by
  have hf : 0 < freqCost := by linarith [freqCost_two]
  have hr := rotationCost_pos
  rw [pulse_jet,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ε*ω*ω^k),turn]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (spin_norm _) (jet_le k) (norm_nonneg _) hr.le))
    (spin_norm _) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  rw [amplitude,mul_pow]
  ring

theorem pulse_within (ε ω : ℝ) (k : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    iteratedDerivWithin k (pulse ε ω) (Icc 0 1) x = iteratedDeriv k (pulse ε ω) x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (pulse_smooth ε ω k).contDiffAt hx

end Frozen
end Crossing
