module

public import Proofs.ScaledSpectrum
public import Proofs.PassageProfile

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

namespace Passage

/-- Completing the square absorbs any fixed dimension in the quartic tail. -/
theorem shape_scaled (n : ℕ) (s : ℝ) :
    Tail.shape s ≤ exp (4*(n:ℝ)^2) * exp (s^2) * (Tail.gauss s ^ 2)^n := by
  unfold Tail.shape Tail.decay Tail.gauss
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  push_cast
  nlinarith [sq_nonneg (s^2-4*(n:ℝ)),sq_nonneg s]

theorem abs_le_exp_sq (s : ℝ) : |s| ≤ exp (s^2) := by
  apply le_trans _ (add_one_le_exp (s^2))
  nlinarith [sq_nonneg (|s|-1),sq_abs s]

theorem spectral_profile (n k : ℕ) (M : ℝ) (hs : 0 < σ) :
    ∃ C > (0:ℝ), ∀ P : Passage n k, P.bounded M g → P.σ = σ →
    ∀ ε > (0:ℝ), ∀ t : ℝ, degrees n fun j =>
      |sigma j (P.A ε t) - sigma j (t • cx P.D)| ≤
        C*√ε*Tail.gauss (t/(σ*√ε)) := by
  obtain ⟨H,hH,hh⟩ := scaled_spectrum n
  obtain ⟨K,hK,hp⟩ := profile_bound k M
  let L := 1 + σ*|M| + K*|M|/σ*exp (4*(n:ℝ)^2)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨H*L,by positivity,?_⟩
  intro P h hσ ε he t j hj
  let s := t/(σ*√ε)
  have he' : 0 < √ε := sqrt_pos.mpr he
  have hbase : ‖t • cx P.D‖ ≤ L*√ε*exp (s^2) := by
    have ht : |t| = |s| *(σ*√ε) := by
      rw [← abs_of_pos (mul_pos hs he')]
      change |t| = |t/(σ*√ε)| * |σ*√ε|
      rw [← abs_mul,div_mul_cancel₀ _ (mul_pos hs he').ne']
    have hL' : σ*|M| ≤ L := by
      have hq : 0 ≤ K*|M|/σ*exp (4*(n:ℝ)^2) := by positivity
      unfold L
      linarith
    rw [norm_smul,Real.norm_eq_abs,ht]
    apply le_trans (mul_le_mul_of_nonneg_left (h.boundD.trans (le_abs_self M)) (by positivity))
    rw [show |s| *(σ*√ε)*|M| = σ*|M| *√ε*|s| by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hL' he'.le) (abs_le_exp_sq s)
      (abs_nonneg s) (mul_pos hL he').le
  have hpert : ‖P.A ε t - t • cx P.D‖ ≤ L*√ε*exp (s^2)*(Tail.gauss s ^ 2)^n := by
    rw [A,hσ,add_sub_cancel_left,norm_smul,norm_mul,Real.norm_of_nonneg
      (div_pos he' hs).le]
    have hp' := (hp P.ξ h.2.2.1 s).1.trans
      (mul_le_mul_of_nonneg_left (shape_scaled n s) hK.le)
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp' (div_pos he' hs).le)
      (h.boundB.trans (le_abs_self _)) (norm_nonneg _) (by positivity))
    have hL' : K*|M|/σ*exp (4*(n:ℝ)^2) ≤ L :=
      le_add_of_nonneg_left (by positivity)
    convert mul_le_mul_of_nonneg_right hL'
      (show 0 ≤ √ε*exp (s^2)*(Tail.gauss s ^ 2)^n by positivity) using 1 <;> ring
  have hg := Tail.gauss_pos s
  have hη : Tail.gauss s ^ 2 ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ hg.le (Tail.gauss_le s)⟩
  apply (hh _ _ _ _ (by positivity) hη hbase hpert _ hj).trans_eq
  have hc : exp (s^2)*Tail.gauss s = 1 := by
    rw [Tail.gauss,← exp_add,add_neg_cancel,exp_zero]
  change _ = H*L*√ε*Tail.gauss s
  linear_combination H*L*√ε*Tail.gauss s * hc

end Passage
end Crossing
