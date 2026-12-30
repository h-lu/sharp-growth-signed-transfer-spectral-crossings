module

public import Proofs.SpinDeriv
public import Proofs.FiniteUpper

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

theorem pulse_increment (he : 0 < ε) (hw : 0 < ω) (k : ℕ) (x y : ℝ) :
    ‖iteratedDeriv k (pulse ε ω) x - iteratedDeriv k (pulse ε ω) y‖ ≤
      amplitude*(ε*ω)*(freqCost*ω)^k * freqCost * min 1 (ω*|x-y|) := by
  have hd (t) : HasDerivAt (iteratedDeriv k (pulse ε ω))
      (iteratedDeriv (k+1) (pulse ε ω) t) t := by
    rw [iteratedDeriv_succ]
    exact ((pulse_smooth ε ω (k+1)).differentiable_iteratedDeriv k
      (by exact_mod_cast k.lt_succ_self) t).hasDerivAt
  have ha := amplitude_pos
  have hc : 0 < freqCost := by linarith [freqCost_two]
  rw [mul_min_of_nonneg _ _ (by positivity),le_min_iff,mul_one]
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add (pulse_bound he hw k x)
        (pulse_bound he hw k y)).trans ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left freqCost_two (by positivity)
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => pulse_bound he hw (k+1) t)
    (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs,pow_succ] at h
  exact h.trans_eq (by ring)

theorem min_rpow (hβ : β ∈ Ioc (0:ℝ) 1) (hx : 0 ≤ x) : min 1 x ≤ x^β := by
  rcases le_total 1 x with h|h
  · exact (min_le_left _ _).trans (one_le_rpow h hβ.1.le)
  rcases hx.eq_or_lt with rfl|hp
  · simp [zero_rpow hβ.1.ne']
  exact (min_le_right _ _).trans (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hp h hβ.2)

def size (k : ℕ) := amplitude * freqCost^(k+1)

theorem size_pos (k : ℕ) : 0 < size k := by
  have ha := amplitude_pos
  have hc : 0 < freqCost := by linarith [freqCost_two]
  unfold size
  positivity

theorem pulse_cs (he : 0 < ε) (hw : 1 ≤ ω) (hβ : β ∈ Ioc (0:ℝ) 1)
    (hb : ε * ω^(1+(k:ℝ)+β) = 1) :
    cs k β (size k) 0 1 (pulse ε ω) := by
  have hp := zero_lt_one.trans_le hw
  have hf : 1 ≤ freqCost := by linarith [freqCost_two]
  have ha := amplitude_pos
  have hc := zero_lt_one.trans_le hf
  have hq : amplitude*(ε*ω)*(freqCost*ω)^k * freqCost * ω^β = size k := by
    rw [rpow_add hp,rpow_add hp,rpow_one,rpow_natCast] at hb
    rw [size,pow_succ,mul_pow]
    linear_combination amplitude * freqCost ^ k * freqCost * hb
  refine ⟨(pulse_smooth _ _ _).contDiffOn,?_,?_⟩
  · intro j hj x hx
    rw [pulse_within ε ω j hx,← hq]
    apply (pulse_bound he hp j x).trans
    have h₁ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hf hw) hj
    apply (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ amplitude*(ε*ω) by positivity)).trans
    rw [mul_assoc _ freqCost]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le hf (one_le_rpow hw hβ.1.le))
  intro x hx y hy
  rw [pulse_within _ _ _ hx,pulse_within _ _ _ hy,← hq]
  apply (pulse_increment he hp k x y).trans
  rw [mul_assoc _ (ω^β),← mul_rpow hp.le (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (min_rpow hβ (by positivity)) (by positivity)

end Frozen
end Crossing
