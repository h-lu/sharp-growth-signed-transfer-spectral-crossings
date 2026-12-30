module

public import Proofs.DriftIntegral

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
open Adapt

/-- A norm-scaled Hölder estimate for the first j ordered real parts.
The complete spectrum is used as a single cluster. -/
theorem scaled_spectrum (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (X Y : Mat n) (r η : ℝ), 0 < r → η ∈ Ioc 0 1 →
      ‖X‖ ≤ r → ‖Y-X‖ ≤ r*η^n → degrees n fun j =>
        |sigma j Y - sigma j X| ≤ C*r*η := by
  by_cases hn : 1 ≤ n
  · let : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨W⟩ := bounds_exist n n 1 (ρ := 1) one_pos hn
    let D := 2*(matchFactor n*W.defect)
    have hD : 0 ≤ D := mul_nonneg (by norm_num)
      (mul_nonneg (matchFactor_nonneg n) W.defect_pos.le)
    refine ⟨(n:ℝ)*D+1,by positivity,?_⟩
    intro X Y r η hr hη hX hY j hj
    have hB : Good n 1 1 (r⁻¹ • X) := by
      refine ⟨?_,diskCap.full _ _⟩
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),inv_mul_le_iff₀ hr,mul_one]
      exact hX
    have hclose : ‖r⁻¹ • Y - r⁻¹ • X‖ ≤ η^n := by
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),
        inv_mul_le_iff₀ hr]
      exact hY
    obtain ⟨F⟩ := frame_exists (r⁻¹ • X) hη.1
    have hp : paired (r⁻¹ • X) (r⁻¹ • Y) (D*η) := W.matched hB hη F hclose
    have hb : |sigma j (r⁻¹ • Y) - sigma j (r⁻¹ • X)| ≤ j*(D*η) := by
      rw [abs_le]
      constructor <;> linarith [hp.sigma_le hj.2,hp.symm.sigma_le hj.2]
    rw [sigma_scale (inv_pos.mpr hr).le hj.2,sigma_scale (inv_pos.mpr hr).le hj.2,
      ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr] at hb
    have hle : (j:ℝ)*D ≤ n*D+1 := by
      apply le_trans _ (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.2) hD
    apply hb.trans
    convert mul_le_mul_of_nonneg_right hle (mul_pos hr hη.1).le using 1 <;> ring
  refine ⟨1,one_pos,?_⟩
  intro _ _ _ _ _ _ _ _ j hj
  exact (hn (hj.1.trans hj.2)).elim

end Passage
end Crossing
