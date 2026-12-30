module

public import Proofs.DriftSpectrum
public import Proofs.Grid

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

theorem exponential_at_one (X : Mat n) (l : ℝ) :
    U (fun _ => X) (1/l) 1 0 = NormedSpace.exp (l • X) := by
  let Y := fun t : ℝ => NormedSpace.exp (t • (l • X))
  have hd (t) : HasDerivAt Y ((1/l)⁻¹ • (X * Y t)) t := by
    rw [one_div,inv_inv,← smul_mul_assoc]
    exact hasDerivAt_exp_smul_const' _ _
  simpa [Y] using U_classical continuous_const hd 1 0

open Propagation Adapt

/-- The one-cell estimate with d equal to ε controls both signs of neutral time.
The only loss from changing the norm is polynomial in the reciprocal scale. -/
theorem neutral_power (n : ℕ) [NeZero n] (M : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ l : ℝ, 2 ≤ l → ∀ X : Mat n, ‖X‖ ≤ M → sigma 1 X = 0 →
      ‖NormedSpace.exp (l • X)‖ ≤ K*l^(n-1)*exp (K*2) := by
  have hn : 1 ≤ n := NeZero.pos n
  obtain ⟨W⟩ := bounds_exist n n M zero_lt_one hn
  let K := expense n (Fixed.cost W 2) 1
  refine ⟨K,(Fixed.cost_spec W 2).1.trans (expense_ge ..),?_⟩
  intro l hl X hX hs
  have hl' : 0 < l := by linarith
  have he : 0 < 1/l := by positivity
  obtain ⟨hp,_,hc⟩ := Mesh.grid_spec (show (0:ℝ) ≤ 1 by norm_num) zero_lt_one
  have h : estimate (Mesh.grid 0 1 1) (fun _ => X) n 0 1 (1/l) (1/l) K := by
    apply Fixed.uniform W hp (by norm_num) continuousOn_const
      (fun _ _ => ⟨hX,diskCap.full _ _⟩) _ he he
    · exact hc.trans (by rw [mul_div_cancel_right₀ _ he.ne'];norm_num)
    intro i hi y hy
    have := W.radius_pos
    rw [sub_self,norm_zero]
    positivity
  have hu := h 2 ⟨le_rfl,by simpa using hl⟩ 1 (by simp) 0
    (intervalIntegrable_const (c := (0 : Mat n))) 1 ⟨le_rfl,hn⟩ 0 (by simp) 1 (by simp)
  have hd : drive (Mesh.grid 0 1 1) (fun _ => X) 0 1 = (fun _ => X) := by
    simp [drive,interp]
  rw [hd,exponential_at_one,vol_first,S] at hu
  simpa [hs,div_pow,div_div_eq_mul_div,div_eq_mul_inv,← mul_assoc,hl'.ne'] using hu

theorem neutral_estimate (n : ℕ) [NeZero n] (M : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ l : ℝ, 2 ≤ l → 1 ≤ log l → ∀ X : Mat n, ‖X‖ ≤ M → sigma 1 X = 0 →
      ‖NormedSpace.exp (l • X)‖ ≤ exp (K * log l) := by
  obtain ⟨K,hK,hw⟩ := neutral_power n M
  have hk := zero_lt_one.trans_le hK
  refine ⟨3*K+((n-1:ℕ):ℝ),by linarith [Nat.cast_nonneg (α := ℝ) (n-1)],?_⟩
  intro l hl hh X hX hs
  have hp : 0 < l := by linarith
  refine (hw l hl X hX hs).trans ?_
  rw [show K*l^(n-1)*exp (K*2) = exp (log K + (n-1:ℕ) * log l + K*2)
    by rw [exp_add,exp_add,exp_nat_mul,exp_log hk,exp_log hp]]
  exact exp_le_exp.mpr (by nlinarith [log_le_self hk.le])

end Crossing
