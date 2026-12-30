module

public import Proofs.ModelEstimates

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

namespace Passage.bounded
variable (hp : P.bounded M g)
include hp

theorem drift_integral (hx : 0 ≤ x) (hj : j ≤ n) :
    S (fun t => t • cx P.D) j x (-1) = P.weightSum j x := by
  obtain ⟨w,hw,hγ⟩ := hp.ordered
  have hc : Continuous (fun t : ℝ => sigma j (t • cx P.D)) :=
    (continuous_sigma n j).comp (continuous_id.smul continuous_const)
  let f := fun i : Fin n => P.γ (P.G.group i)
  have hanti : Antitone f :=
    fun _ _ ht => hp.anti (hp.groups.group_lt _) (hp.groups.mono ht)
  have hneg : ∫ t in (-1:ℝ)..0, sigma j (t • cx P.D) = (P.inward 0).leading j := by
    rw [intervalIntegral.integral_congr (g := fun t => t * ∑ i : Fin j, f (Fin.castLE hj i).rev),
      intervalIntegral.integral_mul_const,integral_id,Side.leading_eq _ hj,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [inward,hp.groups.flip_eq,f]
      ring
    intro t ht
    dsimp only
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at ht
    have ha : Antitone fun i => (t • w (Fin.revPerm i)).re := by
      simp only [Complex.real_smul,Complex.re_ofReal_mul,hγ,Fin.revPerm_apply]
      exact fun _ _ hij => mul_le_mul_of_nonpos_left (hanti (Fin.rev_le_rev.mpr hij)) ht.2
    rw [((hw.perm Fin.revPerm).scale_real t).sigma_eq ha hj,Finset.mul_sum]
    simp only [Function.comp_apply,Complex.real_smul,Complex.re_ofReal_mul,hγ,Fin.revPerm_apply,f]
  have hpos : ∫ t in (0:ℝ)..x, sigma j (t • cx P.D) = (P.outgoing 0 x).leading j := by
    rw [intervalIntegral.integral_congr (g := fun t => t * ∑ i : Fin j, f (Fin.castLE hj i)),
      intervalIntegral.integral_mul_const,integral_id,Side.leading_eq _ hj,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [outgoing,f]
      ring
    intro t ht
    dsimp only
    rw [uIcc_of_le hx] at ht
    have ha : Antitone fun i => (t • w i).re := by
      simp only [Complex.real_smul,Complex.re_ofReal_mul,hγ]
      exact fun _ _ hij => mul_le_mul_of_nonneg_left (hanti hij) ht.1
    rw [(hw.scale_real t).sigma_eq ha hj,Finset.mul_sum]
    simp only [Complex.real_smul,Complex.re_ofReal_mul,hγ,f]
  rw [S,← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 x),hneg,hpos,add_comm,hp.leading_eq]

end Passage.bounded
end Crossing
