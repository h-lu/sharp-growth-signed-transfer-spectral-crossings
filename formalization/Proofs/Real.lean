module

public import Proofs.Orbit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ}

abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def realPart (v : Vec n) : RVec n := WithLp.toLp 2 fun i => (v i).re
def imagPart (v : Vec n) : RVec n := WithLp.toLp 2 fun i => (v i).im
def cxVec (v : RVec n) : Vec n := WithLp.toLp 2 fun i => (v i : ℂ)

theorem vec_parts_sq (v : Vec n) :
    ‖v‖^2 = ‖realPart v‖^2 + ‖imagPart v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Complex.sq_norm, Complex.normSq_apply,
    Finset.sum_add_distrib, realPart, imagPart, WithLp.ofLp_toLp, Real.norm_eq_abs,
    sq_abs, ← pow_two]

@[simp] theorem cxVec_norm (v : RVec n) : ‖cxVec v‖ = ‖v‖ := by
  simp [cxVec, EuclideanSpace.norm_eq, Complex.norm_real]

theorem norm_matrix_bound {𝕜 : Type} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ v : EuclideanSpace 𝕜 (Fin n), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC ha

theorem cx_real_act (B : RMat n) (v : Vec n) :
    realPart (act (cx B) v) = Matrix.toEuclideanLin B (realPart v) := by
  ext i
  change (∑ j, (B i j : ℂ) * v j).re = ∑ j, B i j * (v j).re
  simp

theorem cx_imag_act (B : RMat n) (v : Vec n) :
    imagPart (act (cx B) v) = Matrix.toEuclideanLin B (imagPart v) := by
  ext i
  change (∑ j, (B i j : ℂ) * v j).im = ∑ j, B i j * (v j).im
  simp

theorem cxVec_act (B : RMat n) (v : RVec n) :
    act (cx B) (cxVec v) = cxVec (Matrix.toEuclideanLin B v) := by
  ext i : 1
  change (∑ j, (B i j : ℂ) * (v j : ℂ)) = ((∑ j, B i j * v j : ℝ) : ℂ)
  simp

theorem cx_norm (B : RMat n) : ‖cx B‖ = ‖B‖ := by
  refine le_antisymm (norm_matrix_bound _ (norm_nonneg _) ?_)
    (norm_matrix_bound _ (norm_nonneg _) ?_)
  · intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖act (cx B) v‖^2 ≤ _
    rw [vec_parts_sq, cx_real_act, cx_imag_act, mul_pow, vec_parts_sq v, mul_add,
      ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec B (realPart v)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec B (imagPart v)) 2)
  · intro v
    have h := norm_act_le (cx B) (cxVec v)
    rw [cxVec_act, cxVec_norm, cxVec_norm] at h
    exact h


def complexify (n : ℕ) : RMat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := cx
    map_add' := by intro A B; ext i j; simp [cx]
    map_smul' := by intro r A; ext i j; simp [cx] }

def matRe (n : ℕ) : Mat n →L[ℝ] RMat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.map Complex.re
    map_add' := by intro A B; ext i j; simp
    map_smul' := by intro r A; ext i j; simp }

@[simp] theorem matRe_cx (B : RMat n) : matRe n (cx B) = B := rfl

theorem real_cx (B : RMat n) : realMat (cx B) := fun _ _ => rfl

theorem cx_matRe {B : Mat n} (h : realMat B) : cx (matRe n B) = B := by
  ext i j : 1
  exact Complex.ext rfl (h i j).symm

theorem real_unique (B : Mat n) : realMat B ↔ ∃! R : RMat n, cx R = B := by
  constructor
  · intro h
    exact ⟨matRe n B,cx_matRe h,fun R hR => congrArg (matRe n) hR⟩
  · rintro ⟨R,rfl,_⟩
    exact real_cx R

@[simp] theorem matRe_one : matRe n 1 = 1 := Matrix.map_one Complex.re rfl rfl

@[simp] theorem matRe_mul (A : RMat n) (B : Mat n) :
    matRe n (cx A * B) = A * matRe n B := by
  ext i j
  change (∑ k, (A i k : ℂ) * B k j).re = ∑ k, A i k * (B k j).re
  simp

namespace Support

theorem realFundamental {n : ℕ} (A : ℝ → RMat n) (a b ε : ℝ)
    (hab : a ≤ b) (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) :
    (∀ B : RMat n, ‖cx B‖ = ‖B‖ ∧ realMat (cx B)) ∧
    (∀ B : Mat n, realMat B ↔ ∃! R : RMat n, cx R = B) ∧
    ∀ t ∈ Icc a b, ∃ Y : ℝ → RMat n,
      Y t = 1 ∧ AbsolutelyContinuousOnInterval Y a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt Y (ε⁻¹ • (A x * Y x)) x) ∧
      ∀ x ∈ Icc a b, cx (Y x) = U (cx ∘ A) ε x t ∧
        (ContinuousOn A (Icc a b) → HasDerivWithinAt Y (ε⁻¹ • (A x * Y x)) (Icc a b) x) := by
  refine ⟨fun B => ⟨cx_norm B,real_cx B⟩,real_unique,?_⟩
  intro t ht
  have hi : IntervalIntegrable (cx ∘ A) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((complexify n).integrableOn_comp hA)
  have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hu := evolves_U hab hi ht' ε
  refine ⟨fun x => matRe n (U (cx ∘ A) ε x t), ?_,
    (matRe n).lipschitzWith.comp_absolutelyContinuousOnInterval hu.1, ?_, ?_⟩
  · exact (congrArg (matRe n) (Volterra.U_self hi ht' ε)).trans matRe_one
  · filter_upwards [hu.2] with x hx
    simpa only [Function.comp_def,map_smul,matRe_mul] using
      (matRe n).hasFDerivAt.comp_hasDerivAt x hx
  · intro x hx
    have hx' : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    refine ⟨cx_matRe (U_real hab hi ht' hx' ε (fun y _ => real_cx (A y))),?_⟩
    intro hc
    have hd := deriv_U hab ((complexify n).continuous.comp_continuousOn hc) ht hx ε
    change HasDerivWithinAt (fun y => U (cx ∘ A) ε y t)
      (ε⁻¹ • (cx (A x) * U (cx ∘ A) ε x t)) (Icc a b) x at hd
    simpa only [Function.comp_def,map_smul,matRe_mul] using
      (matRe n).hasFDerivAt.comp_hasDerivWithinAt x hd

end Support
end Crossing
