module

public import Proofs.FrozenUpper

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

def width (τ L₀ : ℝ) (k : ℕ) := exp (-1) / (L₀ * (k:ℝ)^(τ-1))

def budget (τ L₀ L : ℝ) := 2*(L*L₀/exp (-1)+1)*(2:ℝ)^τ

theorem factorial_power (hτ : 1 ≤ τ) (k : ℕ) :
    (k.factorial:ℝ)^τ/(k.factorial:ℝ) ≤ ((k:ℝ)^(τ-1))^k := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  rw [← rpow_sub_one hf.ne',← rpow_mul_natCast (Nat.cast_nonneg _),mul_comm (τ-1),
    rpow_natCast_mul (Nat.cast_nonneg _)]
  exact rpow_le_rpow hf.le (by exact_mod_cast Nat.factorial_le_pow k) (sub_nonneg.mpr hτ)

theorem width_pos (hL₀ : 0 < L₀) (hk : 0 < (k:ℝ)) (τ : ℝ) : 0 < width τ L₀ k := by
  unfold width
  positivity

theorem gevrey_error (hτ : 1 ≤ τ) (hL₀ : 0 < L₀) (he : 0 < ε) (hM : 0 ≤ M)
    (hk : 0 < (k:ℝ)) (hl : log (1/ε) ≤ (k:ℝ)) :
    2*(M*L₀^k*(k.factorial:ℝ)^τ)*width τ L₀ k ^ k/(k.factorial:ℝ) ≤ 2*M*ε := by
  have hw := width_pos hL₀ hk τ
  have hs : exp (-1)^k ≤ ε := by
    rw [← exp_nat_mul,← le_log_iff_exp_le he]
    rw [one_div,log_inv] at hl
    linarith
  have hh : L₀ * (k:ℝ)^(τ-1)*width τ L₀ k = exp (-1) := by
    unfold width
    exact mul_div_cancel₀ _ (by positivity)
  calc
    _ = 2*M * (L₀^k * ((k.factorial:ℝ)^τ/(k.factorial:ℝ)) * width τ L₀ k ^ k) := by ring
    _ ≤ 2*M * (L₀^k * ((k:ℝ)^(τ-1))^k * width τ L₀ k ^ k) := by
      gcongr
      exact factorial_power hτ k
    _ ≤ _ := by rw [← mul_pow,← mul_pow,hh];gcongr

theorem budget_pos (hL₀ : 0 < L₀) (hL : 0 ≤ L) (τ : ℝ) : 0 < budget τ L₀ L := by
  unfold budget
  positivity

theorem gevrey_price (hτ : 1 ≤ τ) (hL₀ : 0 < L₀) (hL : 0 ≤ L) (hl : b-a ≤ L)
    (hy : 1 ≤ y) (hk : 1 ≤ (k:ℝ)) (hu : (k:ℝ) ≤ 2*y) :
    ((b-a)/width τ L₀ k+1)*(1+k) ≤ budget τ L₀ L*y^τ := by
  have hk' := zero_lt_one.trans_le hk
  have hy' := zero_lt_one.trans_le hy
  have hτ' := sub_nonneg.mpr hτ
  have hw := width_pos hL₀ hk' τ
  have hf : (b-a)/width τ L₀ k + 1 ≤ (L*L₀/exp (-1)+1)*(k:ℝ)^(τ-1) := by
    rw [add_mul,one_mul]
    refine add_le_add ((div_le_div_of_nonneg_right hl hw.le).trans_eq ?_)
      (one_le_rpow hk hτ')
    unfold width
    rw [div_div_eq_mul_div]
    ring
  calc
    _ ≤ (L*L₀/exp (-1)+1)*(k:ℝ)^(τ-1)*(2*k) :=
      mul_le_mul hf (by linarith) (by positivity) (by positivity)
    _ = 2*(L*L₀/exp (-1)+1)*(k:ℝ)^τ := by rw [rpow_sub_one hk'.ne'];field_simp
    _ ≤ 2*(L*L₀/exp (-1)+1)*(2*y)^τ := by
      gcongr
    _ = _ := by rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy'.le,budget];ring

end Frozen
end Crossing
