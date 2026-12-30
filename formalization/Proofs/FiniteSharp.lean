module

public import Proofs.SpinHolder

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

theorem finiteSharp (n k : ℕ) (β : ℝ) (hn : 0 < n) (hβ : β ∈ Ioc 0 1) :
    frozenSharp n (cs k β) (smoothRate (k + β)) := by
  refine ⟨finite_upper hn k hβ.1,?_⟩
  intro j hj
  have hm : 2 ≤ n := by have := hj.1;have := hj.2;omega
  obtain ⟨T,ht,hw⟩ := embedding hm
  let ω := fun ε => (step (k+β) ε)⁻¹
  have hk := zero_lt_one.trans_le basisCost_one
  refine ⟨size k,basisCost*basisCost,3/5,fun ε => T ∘ pulse ε (ω ε),
    size_pos k,by positivity,by norm_num,?_⟩
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  have hs := hβ.1
  obtain ⟨hδ,h₀,_,hd,_⟩ := step_balance (by positivity : 0 < k+β) ⟨he,he'⟩
  have hω : 1 ≤ ω ε := one_le_inv₀ hδ |>.mpr h₀
  have hv := hw (pulse_witness he (zero_lt_one.trans_le hω)) basisCost_one he
  have hcs := pulse_cs he hω hβ (smooth_power he hs k)
  refine ⟨map_cs ht hcs (size_pos k).le,hv.properties hj ?_⟩
  have heq : ε * ω ε = smoothRate (k+β) ε := by
    rw [show ω ε = (step (k+β) ε)⁻¹ from rfl,← div_eq_mul_inv,div_eq_iff hδ.ne',mul_comm,hd]
  rw [heq]

end Crossing
