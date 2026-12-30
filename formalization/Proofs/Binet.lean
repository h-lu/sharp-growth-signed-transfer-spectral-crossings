module

public import Crossing.Base
public import Proofs.Vendor.CauchyBinet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ}

/-- Increasing coordinates for a minor, including the empty minor. -/
def indexSet (I : Index n j) : Finset (Fin n) := Finset.univ.image I

@[simp] theorem indexSet_card (I : Index n j) : (indexSet I).card = j := by
  simp [indexSet, Finset.card_image_of_injective _ I.injective]

theorem index_mem (I : Index n j) (i : Fin j) : I i ∈ indexSet I :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem index_eq (I J : Index n j) (h : ∀ i, I i ∈ indexSet J) : I = J :=
  (Finset.orderEmbOfFin_unique' (indexSet_card J) h).trans
    (Finset.orderEmbOfFin_unique' (indexSet_card J) (index_mem J)).symm

/-- Cauchy–Binet with both submatrices in the same increasing order.
Reindex the rows and columns of the principal minor simultaneously. -/
theorem binet (A : Matrix (Fin j) (Fin n) ℂ) (B : Matrix (Fin n) (Fin j) ℂ) :
    (A*B).det = ∑ I : Index n j, (A.submatrix id I).det * (B.submatrix I id).det := by
  rw [OAI.Problem336.CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  refine Finset.sum_bij (fun s h => s.orderEmbOfFin (Finset.mem_powersetCard.mp h).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro s hs t ht he
    have h := congrArg (indexSet (n := n) (j := j)) he
    simpa only [indexSet, Finset.image_orderEmbOfFin_univ] using h
  · intro I _
    refine ⟨indexSet I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, indexSet_card I⟩, ?_⟩
    exact (Finset.orderEmbOfFin_unique' _ (index_mem I)).symm
  · intro s hs
    let hc := (Finset.mem_powersetCard.mp hs).2
    let I := s.orderEmbOfFin hc
    rw [← Matrix.det_submatrix_equiv_self (s.orderIsoOfFin hc).toEquiv]
    change ((B*A).submatrix I I).det = (A.submatrix id I).det * (B.submatrix I id).det
    rw [Matrix.submatrix_mul B A I id I Function.bijective_id, Matrix.det_mul, mul_comm]

theorem wedge_mul (j : ℕ) (A B : Mat n) :
    wedge j (A*B) = wedge j A * wedge j B := by
  ext I J
  rw [wedge, Matrix.of_apply, Matrix.submatrix_mul A B I id J Function.bijective_id,
    binet, Matrix.mul_apply]
  rfl

theorem det_submatrix_one (I J : Index n j) :
    ((1 : Mat n).submatrix I J).det = (1 : Compound n j) I J := by
  by_cases h : I = J
  · subst J
    rw [Matrix.submatrix_one _ I.injective, Matrix.det_one, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i,hi⟩ : ∃ i, I i ∉ indexSet J := by
      by_contra! h'
      exact h (index_eq I J h')
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro k
    exact Matrix.one_apply_ne (fun e => hi (e.symm ▸ index_mem J k))

@[simp] theorem wedge_one (j n : ℕ) : wedge j (1 : Mat n) = 1 :=
  Matrix.ext (fun I J => det_submatrix_one I J)

theorem wedge_star (j : ℕ) (A : Mat n) : wedge j Aᴴ = (wedge j A)ᴴ := by
  ext I J
  exact Matrix.det_conjTranspose (A.submatrix J I)

theorem wedge_inv (j : ℕ) {A : Mat n} (hA : A.det ≠ 0) :
    (wedge j A)⁻¹ = wedge j A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← wedge_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), wedge_one]

end Crossing

