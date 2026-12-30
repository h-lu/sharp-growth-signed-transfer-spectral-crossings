module

public import Crossing.Blocks

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open scoped ComplexOrder

variable {n : ℕ} {Z L : Mat n} {G : Groups n}

theorem rows_mul (A B : Mat n) (I : Rows n) : rows (A*B) I = rows A I * B := by
  ext i j
  rfl

theorem prefix_gram_unit (I : Rows n) (hZ : Z.det ≠ 0) :
    IsUnit ((rows Z I) * (rows Z I)ᴴ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_self_mul_conjTranspose,
    ← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_exists_right_inverse]
  refine ⟨Z⁻¹.submatrix id (fun i : I => i.val), ?_⟩
  rw [rows, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ)]
  exact Matrix.submatrix_one _ Subtype.val_injective

theorem prior_self (G : Groups n) (Z : Mat n) (k : ℕ) :
    (priorProjection G Z k)ᴴ = priorProjection G Z k := by
  simp only [priorProjection, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem prior_reproduce (G : Groups n) (hZ : Z.det ≠ 0) (k : ℕ) :
    rows Z (G.before k) * priorProjection G Z k = rows Z (G.before k) := by
  unfold priorProjection
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (prefix_gram_unit _ hZ),
    Matrix.one_mul]

theorem prior_row (G : Groups n) (hZ : Z.det ≠ 0) (i j : Fin n) (k : ℕ)
    (hi : G.group i < k) : (Z * priorProjection G Z k) i j = Z i j := by
  have h := prior_reproduce G hZ k
  rw [← rows_mul] at h
  exact congrArg (fun D : Matrix (G.before k) (Fin n) ℂ =>
    D ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩ j) h

namespace Groups

def lower (G : Groups n) (L : Mat n) : Prop :=
  ∀ i j, G.group i < G.group j → L i j = 0

theorem lowerUnit.lower (h : G.lowerUnit L) : G.lower L := by
  intro i j hij
  have hn : i ≠ j := fun e => hij.ne (congrArg G.group e)
  rw [h i j hij.le, Matrix.one_apply_ne hn]

theorem lowerUnit.det_one (h : G.lowerUnit L) (hG : G.valid) : L.det = 1 := by
  have ht : L.IsLowerTriangular := by
    intro i j hij
    have hj : i < j := hij
    rw [h i j (hG.2.1 hj.le), Matrix.one_apply_ne hj.ne]
  rw [Matrix.det_of_isLowerTriangular L ht]
  exact Finset.prod_eq_one (fun i _ => by rw [h i i le_rfl, Matrix.one_apply_eq])

theorem lower.inv (h : G.lower L) (hd : L.det ≠ 0) : G.lower L⁻¹ := by
  let _ := Matrix.invertibleOfIsUnitDet L (isUnit_iff_ne_zero.mpr hd)
  have h' : L.BlockTriangular (fun i => OrderDual.toDual (G.group i)) := by
    intro i j hij
    exact h i j hij
  intro i j hij
  exact Matrix.blockTriangular_inv_of_blockTriangular h' (i := i) (j := j) hij

theorem lowerUnit.inv (h : G.lowerUnit L) (hG : G.valid) : G.lowerUnit L⁻¹ := by
  have hd : L.det ≠ 0 := by rw [h.det_one hG]; exact one_ne_zero
  have hh := h.lower.inv hd
  intro i j hij
  have he := Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hd)
  calc
    L⁻¹ i j = (1 * L⁻¹) i j := by rw [one_mul]
    _ = (L * L⁻¹) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_or_ge (G.group k) (G.group i) with hk|hk
      · rw [hh k j (hk.trans_le hij), mul_zero, mul_zero]
      · rw [h i k hk]
    _ = _ := by rw [he]

end Groups


theorem prior_absorb (hL : G.lower L) (hZ : Z.det ≠ 0) (k : ℕ) :
    priorProjection G (L*Z) k * priorProjection G Z k = priorProjection G (L*Z) k := by
  have he : rows (L*Z) (G.before k) * priorProjection G Z k = rows (L*Z) (G.before k) := by
    rw [← rows_mul, Matrix.mul_assoc]
    ext i j
    change (L * (Z * priorProjection G Z k)) i.val j = (L*Z) i.val j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    rcases lt_or_ge (G.group m) k with h|h
    · rw [prior_row G hZ m j k h]
    · have hi : G.group i.val < k := (Finset.mem_filter.mp i.property).2
      rw [hL _ _ (hi.trans_le h), zero_mul, zero_mul]
  let T := rows (L * Z) (G.before k)
  change Tᴴ * (T * Tᴴ)⁻¹ * T * priorProjection G Z k = _
  rw [Matrix.mul_assoc, show T * priorProjection G Z k = T from he]
  rfl

theorem prior_invariant (hL : G.lower L) (hd : L.det ≠ 0) (hZ : Z.det ≠ 0) (k : ℕ) :
    priorProjection G (L*Z) k = priorProjection G Z k := by
  have hd' : (L*Z).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hZ
  have ha := prior_absorb hL hZ k
  have hb := prior_absorb (hL.inv hd) hd' k
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mul] at hb
  apply_fun Matrix.conjTranspose at hb
  rw [Matrix.conjTranspose_mul, prior_self, prior_self] at hb
  exact ha.symm.trans hb

theorem elimination_lower (G : Groups n) (hZ : Z.det ≠ 0) :
    G.lowerUnit (residualRows G Z * Z⁻¹) := by
  intro i j hij
  let k := G.group i
  let T := rows Z (G.before k)
  let C := Z * (Tᴴ * (T * Tᴴ)⁻¹)
  have he : (residualRows G Z * Z⁻¹) i j =
      (Z * (1 - priorProjection G Z k) * Z⁻¹) i j := rfl
  rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.sub_apply,
    Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ), sub_eq_self]
  have hp : Z * priorProjection G Z k = C * T :=
    (Matrix.mul_assoc Z (Tᴴ * (T * Tᴴ)⁻¹) T).symm
  rw [hp, Matrix.mul_assoc, show T * Z⁻¹ = rows (Z * Z⁻¹) (G.before k) from
    (rows_mul Z Z⁻¹ _).symm, Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ),
    Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  have hs : G.group s.val < k := (Finset.mem_filter.mp s.property).2
  have hsj : s.val ≠ j := fun h => (hs.trans_le hij).ne (congrArg G.group h)
  change C i s * (1 : Mat n) s.val j = 0
  rw [Matrix.one_apply_ne hsj, mul_zero]

end Crossing

