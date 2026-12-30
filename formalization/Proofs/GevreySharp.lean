module

public import Proofs.SpinGevrey

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
open Frozen

theorem gevreySharp (n : ℕ) (τ L₀ : ℝ) (hn : 0 < n) (hτ : 1 ≤ τ) (hL : 0 < L₀) :
    frozenSharp n (fun M => gevrey τ M L₀) (gevreyRate τ) := by
  refine ⟨gevrey_upper hn hτ hL,?_⟩
  intro j hj
  have hm : 2 ≤ n := by have := hj.1;have := hj.2;omega
  obtain ⟨T,ht,hw⟩ := embedding hm
  have ha := amplitude_pos
  have hf : 0 < freqCost := by linarith [freqCost_two]
  have hk := zero_lt_one.trans_le basisCost_one
  have hc := multiplier_pos hτ hL
  refine ⟨amplitude*(L₀/freqCost),basisCost*basisCost,3/5*multiplier τ L₀,
    fun ε => T ∘ pulse ε (frequency τ L₀ ε),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [near_pos,log_inv_tends.eventually (eventually_ge_atTop 1)] with ε he hs
  have hv := hw (pulse_witness he (frequency_pos hτ hL hs)) basisCost_one he
  refine ⟨map_gevrey ht (pulse_gevrey he hτ hL hs),hv.properties hj ?_⟩
  rw [frequency_balance hτ hs,mul_assoc]

end Crossing
