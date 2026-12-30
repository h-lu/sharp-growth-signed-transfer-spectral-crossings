module

public import Proofs.Leading

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
namespace Replacement
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : Matrix ι κ ℂ} {H D : Matrix ι ι ℂ} {i : ι}

def pseudo (A : Matrix ι κ ℂ) := Aᴴ * (A*Aᴴ)⁻¹

omit [DecidableEq κ] in
theorem pseudo_right (h : IsUnit (A*Aᴴ).det) : A * pseudo A = 1 := by
  rw [pseudo,← Matrix.mul_assoc,mul_nonsing_inv _ h]

omit [DecidableEq κ] in
theorem pseudo_gram (h : IsUnit (A*Aᴴ).det) : (pseudo A)ᴴ * pseudo A = (A*Aᴴ)⁻¹ := by
  rw [pseudo,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_nonsing_inv,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc A,
    mul_nonsing_inv _ h,mul_one]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem gram_diag (A : Matrix ι κ ℂ) (i : ι) :
    (A * Aᴴ) i i = ((∑ j, ‖A i j‖^2 : ℝ) : ℂ) := by
  simp [Matrix.mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem det_row_one (hd : ∀ j, j ≠ i → ∀ k, D j k = (1 : Matrix ι ι ℂ) j k) :
    D.det = D i i := by
  have he : D = (1 : Matrix ι ι ℂ).updateRow i (∑ k, D i k • (1 : Matrix ι ι ℂ) k) := by
    ext j l
    by_cases hj : j = i
    · subst j
      rw [Matrix.updateRow_self,Finset.sum_apply]
      simp [Matrix.one_apply]
    rw [Matrix.updateRow_ne hj,hd j hj]
  calc
    D.det = _ := congrArg Matrix.det he
    _ = _ := by rw [det_updateRow_sum,smul_eq_mul,det_one,mul_one]

theorem cofactor (hh : ∀ j, j ≠ i → ∀ k, k ≠ i → D j k = H j k) :
    D.adjugate i i = H.adjugate i i := by
  have row (X Y : Matrix ι ι ℂ) (h : ∀ j, j ≠ i → ∀ k, X j k = Y j k) :
      X.adjugate i i = Y.adjugate i i := by
    rw [adjugate_apply,adjugate_apply]
    congr 1
    ext j k
    by_cases he : j = i
    · subst j; rw [updateRow_self,updateRow_self]
    rw [updateRow_ne he,updateRow_ne he,h j he]
  let C := D.updateRow i (H i)
  trans C.adjugate i i
  · exact row D C (fun j hj k => by rw [show C j = D j from updateRow_ne hj])
  change C.adjugateᵀ i i = H.adjugateᵀ i i
  rw [adjugate_transpose,adjugate_transpose]
  apply row
  intro j hj k
  change C k j = H k j
  by_cases hk : k = i
  · subst k;exact congrFun (show C i = H i from updateRow_self) j
  rw [show C k = D k from updateRow_ne hk,hh k hk j hj]

theorem det_bump (H : Matrix ι ι ℂ) (i : ι) (r : ℂ)
    (h : ∀ j k, D j k = if j = i ∧ k = i then H j k + r else H j k) :
    D.det = H.det + r * H.adjugate i i := by
  have he : D = H.updateRow i (H i + r • Pi.single i 1) := by
    ext j k
    rw [h]
    by_cases hj : j = i
    · subst j
      rw [updateRow_self]
      by_cases hk : k = i <;> simp [hk]
    rw [updateRow_ne hj,ite_eq_right (fun h => hj h.1)]
  rw [he,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,adjugate_apply]

theorem adj_eq (h : IsUnit H.det) : H.adjugate = H.det • H⁻¹ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_inv_smul₀ (isUnit_iff_ne_zero.mp h)]

end Replacement
end Crossing

