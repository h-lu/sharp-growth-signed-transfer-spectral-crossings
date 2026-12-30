module

public import Crossing.Moments
public import Proofs.Additive

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ}

def actAt {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : Vect κ) (i : ι) : Matrix ι κ ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => act M v i
    map_add' := by intro M N; simp [act]
    map_smul' := by intro c M; simp [act] }

theorem act_decomposable (F : Mat n) (X : Matrix (Fin n) (Fin j) ℂ) :
    act (wedge j F) (decomposable X) = decomposable (F * X) := by
  ext I : 1
  change (∑ J : Index n j, (F.submatrix I J).det * (X.submatrix J id).det) =
    ((F * X).submatrix I id).det
  rw [Matrix.submatrix_mul F X I id id Function.bijective_id, binet]
  rfl

theorem column_deriv (F : Mat n) (X : Matrix (Fin n) (Fin j) ℂ) (I : Index n j) :
    HasDerivAt (fun z : ℂ => decomposable (((1 : Mat n) + z • F) * X) I)
      ((∑ i, decomposable (replaceColumn F X i)) I) 0 := by
  have hd : HasDerivAt (fun z : ℂ => ((1 : Mat n) + z • F) * X) (F * X) 0 := by
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℂ)).smul_const (F * X)).const_add X)
  have h := det_deriv_columns ((minorMap I id).hasFDerivAt.comp_hasDerivAt 0 hd)
  simp only [Function.comp_apply, zero_smul, add_zero, Matrix.one_mul] at h
  convert h using 1
  · rfl
  change PiLp.proj (𝕜 := ℂ) 2 (fun _ : Index n j => ℂ) I (∑ i, decomposable (replaceColumn F X i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((replaceColumn F X i).submatrix I id).det =
    ((X.submatrix I id).updateCol i (fun r => (F*X) (I r) i)).det
  congr 1
  ext a b
  by_cases hb : b = i <;> simp [replaceColumn, hb]

namespace Support

theorem exteriorAction {n j : ℕ} (hj : j ∈ Icc 1 n) (F : Mat n)
    (X : Matrix (Fin n) (Fin j) ℂ) :
    act (wedge j F) (decomposable X) = decomposable (F * X) ∧
    act (additive j F) (decomposable X) =
      ∑ i, decomposable (replaceColumn F X i) := by
  refine ⟨act_decomposable F X, ?_⟩
  ext I : 1
  have h := (actAt (decomposable X) I).hasFDerivAt.comp_hasDerivAt 0 (wedge_deriv j F)
  change HasDerivAt (fun z : ℂ => act (wedge j (1 + z • F)) (decomposable X) I)
    (act (additiveMap n j F) (decomposable X) I) 0 at h
  simp only [act_decomposable] at h
  rw [additive_eq]
  exact h.unique (column_deriv F X I)

end Support
end Crossing
