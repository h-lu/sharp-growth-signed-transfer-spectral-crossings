module

public import Proofs.SpinDeriv
public import Proofs.GevreyUpper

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

def frequency (τ L₀ ε : ℝ) := L₀/freqCost * (log (1/ε)/(2*τ))^τ

def multiplier (τ L₀ : ℝ) := L₀/freqCost / (2*τ)^τ

theorem frequency_pos (hτ : 1 ≤ τ) (hl : 0 < L₀) (hs : 1 ≤ log (1/ε)) :
    0 < frequency τ L₀ ε := by
  have hf : 0 < freqCost := by linarith [freqCost_two]
  have h₁ := zero_lt_one.trans_le hτ
  have h₂ := zero_lt_one.trans_le hs
  unfold frequency
  positivity

theorem multiplier_pos (hτ : 1 ≤ τ) (hl : 0 < L₀) : 0 < multiplier τ L₀ := by
  have hf : 0 < freqCost := by linarith [freqCost_two]
  have h₁ := zero_lt_one.trans_le hτ
  unfold multiplier
  positivity

theorem frequency_balance (hτ : 1 ≤ τ) (hs : 1 ≤ log (1/ε)) (L₀ : ℝ) :
    ε * frequency τ L₀ ε = multiplier τ L₀ * gevreyRate τ ε := by
  have h₁ := zero_lt_one.trans_le hτ
  rw [frequency,div_rpow (zero_le_one.trans hs) (by positivity),multiplier,gevreyRate]
  ring

theorem factorial_exp (hy : 0 ≤ y) (hτ : 1 ≤ τ) (k : ℕ) :
    (y^τ)^k ≤ (exp y)^τ * (k.factorial:ℝ)^τ := by
  rw [← rpow_mul_natCast hy,mul_comm τ,rpow_natCast_mul hy,
    ← mul_rpow (exp_pos _).le (Nat.cast_nonneg _)]
  exact rpow_le_rpow (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp y hy k)) (zero_le_one.trans hτ)

/-- Two copies of the same exponential absorb the prefactor and the k-th power.
This leaves the prescribed Gevrey length scale unchanged, even for k = 0. -/
theorem frequency_bound (he : 0 < ε) (hτ : 1 ≤ τ) (hl : 0 < L₀) (hs : 1 ≤ log (1/ε)) (k : ℕ) :
    amplitude * (ε*frequency τ L₀ ε) * (freqCost * frequency τ L₀ ε)^k ≤
      (amplitude*(L₀/freqCost))*L₀^k*(k.factorial:ℝ)^τ := by
  let y := log (1/ε)/(2*τ)
  have h₁ := zero_lt_one.trans_le hτ
  have h₂ := zero_lt_one.trans_le hs
  have hy : 0 < y := by unfold y;positivity
  have hf : 0 < freqCost := by linarith [freqCost_two]
  have ha := amplitude_pos
  have hu : freqCost * frequency τ L₀ ε = L₀*y^τ := by
    unfold frequency
    rw [← mul_assoc,mul_div_cancel₀ _ hf.ne']
  have hv : y^τ ≤ (exp y)^τ := rpow_le_rpow hy.le (by linarith [add_one_le_exp y]) h₁.le
  have hw : ε * (exp y)^τ * (exp y)^τ = 1 := by
    rw [← exp_mul,mul_assoc,← exp_add,show y*τ+y*τ = log (1/ε) by unfold y;field_simp;ring,
      exp_log (by positivity)]
    field_simp
  rw [hu,mul_pow]
  change amplitude * (ε * (L₀/freqCost*y^τ)) * _ ≤ _
  calc
    _ ≤ amplitude * (ε * (L₀/freqCost*(exp y)^τ)) *
        (L₀^k * ((exp y)^τ * (k.factorial:ℝ)^τ)) := by
      have := factorial_exp hy.le hτ k
      gcongr
    _ = _ := by
      linear_combination amplitude*(L₀/freqCost)*L₀^k*(k.factorial:ℝ)^τ * hw

theorem pulse_gevrey (he : 0 < ε) (hτ : 1 ≤ τ) (hl : 0 < L₀) (hs : 1 ≤ log (1/ε)) :
    gevrey τ (amplitude*(L₀/freqCost)) L₀ 0 1 (pulse ε (frequency τ L₀ ε)) := by
  refine ⟨fun k => (pulse_smooth _ _ _).contDiffOn,?_⟩
  intro k x hx
  rw [pulse_within _ _ k hx]
  exact (pulse_bound he (frequency_pos hτ hl hs) _ _).trans (frequency_bound he hτ hl hs k)

end Frozen
end Crossing
