module

public import Proofs.Binet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section MatrixCalculus
variable {ι κ τ σ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]

def getEntry (i : ι) (j : κ) : Matrix ι κ ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)

def minorMap (r : τ → ι) (c : σ → κ) :
    Matrix ι κ ℂ →L[ℂ] Matrix τ σ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.submatrix r c
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def colMap (ι : Type) [Fintype ι] : Matrix ι ι ℂ →L[ℂ] (ι → ι → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A i j => A j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def ofEntries (ι κ : Type) [Fintype ι] [Fintype κ] : (ι → κ → ℂ) →L[ℂ] Matrix ι κ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap

variable [DecidableEq ι]

def detMultilinear (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℂ (fun _ : ι => ι → ℂ) ℂ :=
  { (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap with
    cont := (ofEntries ι ι).continuous.matrix_det }

theorem det_col (A : Matrix ι ι ℂ) :
    detMultilinear ι (colMap ι A) = A.det := Matrix.det_transpose A

theorem det_smooth {s : WithTop ℕ∞} : ContDiff ℂ s (Matrix.det (n := ι) (R := ℂ)) := by
  have he : (Matrix.det (n := ι) (R := ℂ)) = detMultilinear ι ∘ colMap ι :=
    funext fun A => (det_col A).symm
  rw [he]
  exact (detMultilinear ι).contDiff.comp (colMap ι).contDiff

theorem det_deriv_columns {z : ℂ} {Y : ℂ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ}
    (hd : HasDerivAt Y V z) :
    HasDerivAt (fun u => (Y u).det)
      (∑ i, ((Y z).updateCol i fun j => V j i).det) z := by
  have h := ((detMultilinear ι).hasFDerivAt _).comp_hasDerivAt z
    ((colMap ι).hasFDerivAt.comp_hasDerivAt z hd)
  simp only [Function.comp_def, det_col, ContinuousMultilinearMap.linearDeriv_apply] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← det_col]
  apply congrArg
  funext j k
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    change ((Y z).updateCol i (fun j => V j i)) k i = V k i
    exact Matrix.updateCol_self
  · rw [Function.update_of_ne he]
    change ((Y z).updateCol i (fun j => V j i)) k j = Y z k j
    exact Matrix.updateCol_ne he

end MatrixCalculus


variable {n j : ℕ}

theorem wedge_smooth {s : WithTop ℕ∞} (n j : ℕ) :
    ContDiff ℂ s (wedge (n := n) j) := by
  let W : Mat n → Index n j → Index n j → ℂ :=
    fun A I J => (A.submatrix I J).det
  have hc : ContDiff ℂ s W :=
    contDiff_pi.mpr fun I => contDiff_pi.mpr fun J =>
      det_smooth.comp (minorMap I J).contDiff
  exact (ofEntries _ _).contDiff.comp hc

theorem deriv_shift_one (B : Mat n) :
    HasDerivAt (fun z : ℂ => (1 : Mat n) + z • B) B 0 := by
  simpa only [one_smul] using
    (((hasDerivAt_id' (0 : ℂ)).smul_const B).const_add (1 : Mat n))

theorem det_one_shift (B : Mat n) :
    HasDerivAt (fun z : ℂ => ((1 : Mat n) + z • B).det) B.trace 0 := by
  have h := det_deriv_columns (deriv_shift_one B)
  simp only [zero_smul, add_zero] at h
  convert h using 1
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  have hi := Matrix.det_updateCol_sum (1 : Mat n) i (fun j => B j i)
  simpa [Matrix.one_apply] using hi.symm

/-- The determinant differential on a left-generated tangent needs no inverse. -/
theorem fderiv_det_mul (A Y : Mat n) :
    fderiv ℂ Matrix.det Y (A * Y) = A.trace * Y.det := by
  have hh := (deriv_shift_one A).mul_const Y
  have hdet : HasDerivAt (fun z : ℂ => (((1 : Mat n) + z • A) * Y).det)
      (A.trace * Y.det) 0 := by
    simp only [Matrix.det_mul]
    exact (det_one_shift A).mul_const Y.det
  have h := ((det_smooth (s := 1)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hh
  simpa only [zero_smul, add_zero, one_mul] using (h.unique hdet)

end Crossing

