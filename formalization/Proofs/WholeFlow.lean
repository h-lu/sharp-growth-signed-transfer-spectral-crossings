module

public import Proofs.Duhamel
public import Proofs.ClassicalFlow
public import Proofs.One
public import Proofs.SideBounds
public import Crossing.Merging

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

namespace Whole

theorem chain (h : Continuous A) (ε x y t : ℝ) : U A ε x y * U A ε y t = U A ε x t :=
  U_classical (Y := fun u => U A ε u t) h (fun z => deriv_U_every h _ z _) x y

theorem invert (h : Continuous A) (ε x y : ℝ) : U A ε x y * U A ε y x = 1 := by
  rw [chain h,U_aa]

theorem det (h : Continuous A) (ε x y : ℝ) : (U A ε x y).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (invert h _ _ _)

theorem inv (h : Continuous A) (ε x y : ℝ) : (U A ε x y)⁻¹ = U A ε y x :=
  Matrix.inv_eq_right_inv (invert h _ _ _)

theorem real (h : Continuous A) (hr : ∀ t, realMat (A t)) (ε x y : ℝ) : realMat (U A ε x y) :=
  U_real min_le_max (h.intervalIntegrable (min x y) (max x y))
    (by rw [uIcc_of_le min_le_max];exact ⟨min_le_right ..,le_max_right ..⟩)
    (by rw [uIcc_of_le min_le_max];exact ⟨min_le_left ..,le_max_left ..⟩) _ (fun t _ => hr t)

theorem reverse (h : Continuous A) (ε x a : ℝ) :
    HasDerivAt (fun t => U A ε a t) ((-ε⁻¹) • (U A ε a x * A x)) x := by
  have h₁ : min a x - 1 < a := by linarith [min_le_left a x]
  have h₂ : a < max a x + 1 := by linarith [le_max_left a x]
  have h₃ : min a x - 1 < x := by linarith [min_le_right a x]
  have h₄ : x < max a x + 1 := by linarith [le_max_right a x]
  exact (Green.deriv_reverse h.continuousOn ⟨h₁.le,h₂.le⟩ ⟨h₃.le,h₄.le⟩ ε).hasDerivAt
    (Icc_mem_nhds h₃ h₄)

theorem forward_one (h : Continuous A) (x a : ℝ) :
    HasDerivAt (fun t => U A 1 t a) (A x * U A 1 x a) x := by
  simpa using deriv_U_every h 1 x a

theorem reverse_one (h : Continuous A) (x a : ℝ) :
    HasDerivAt (fun t => U A 1 a t) (-(U A 1 a x * A x)) x := by
  simpa using reverse h 1 x a

theorem cont (h : Continuous A) (ε a : ℝ) : Continuous (fun x => U A ε x a) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_U_every h ε x a).continuousAt

theorem cont_rev (h : Continuous A) (ε a : ℝ) : Continuous (fun x => U A ε a x) :=
  continuous_iff_continuousAt.mpr fun x => (reverse h ε x a).continuousAt

def cost (n : ℕ) (K : ℝ) := exp (compoundCost n * K)
theorem cost_pos (n : ℕ) (K : ℝ) : 0 < cost n K := exp_pos _

theorem mass_le (ha : Integrable A) (hab : a ≤ b) (hm : (∫ t, ‖A t‖) ≤ K) :
    (∫ t in a..b, ‖A t‖) ≤ K := by
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_le_integral ha.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans hm

theorem bound [NeZero n] (ha : Integrable A) (hm : (∫ t, ‖A t‖) ≤ K) (x t : ℝ) :
    ‖U A 1 x t‖ ≤ cost n K := by
  have hc := compoundCost_pos n
  have hn := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [← vol_first]
  rcases le_total t x with h|h
  · apply (volume_U_le h ha.intervalIntegrable zero_lt_one hn).trans
    rw [div_one]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mass_le ha h hm) hc.le)
  apply (volume_reverse_le h ha.intervalIntegrable zero_lt_one hn).trans
  rw [div_one]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mass_le ha h hm) hc.le)

theorem inv_bound [NeZero n] (hc : Continuous A) (ha : Integrable A) (hm : (∫ t, ‖A t‖) ≤ K)
    (x t : ℝ) : invBound (U A 1 x t) (cost n K) :=
  ⟨det hc _ _ _,bound ha hm x t,by rw [inv hc];exact bound ha hm t x⟩

end Whole
end Crossing

