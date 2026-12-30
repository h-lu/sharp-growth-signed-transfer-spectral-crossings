module

public import Proofs.Groups

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {I J S : Rows n} {X Y Z : Mat n} {a b x ε K : ℝ}

open Matrix

theorem rect_product (I J S : Rows n) (X Y : Mat n)
    (h : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∉ S, X i k * Y k j = 0) :
    rect (X*Y) I J = rect X I S * rect Y S J := by
  ext i j
  change (X*Y) i.val j.val = ∑ k : S, X i.val k.val * Y k.val j.val
  rw [Matrix.mul_apply,Finset.sum_coe_sort S (fun k => X i.val k * Y k j.val)]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk =>
    h _ i.property _ j.property _ hk)).symm

@[simp] theorem rect_unit (I : Rows n) : rect 1 I I = 1 := submatrix_one _ Subtype.val_injective

theorem rect_le [Nonempty I] (X : Mat n) : ‖rect X I I‖ ≤ ‖X‖ :=
  norm_minor X Subtype.val_injective Subtype.val_injective

theorem rect_bound [Nonempty I] (hk : 0 ≤ K) (h : ∀ i ∈ I, ∀ j ∈ I, ‖X i j‖ ≤ K) :
    ‖rect X I I‖ ≤ matrixCost n*K := by
  let Y : Mat n := Matrix.of fun i j => if i ∈ I ∧ j ∈ I then X i j else 0
  have hY : rect X I I = rect Y I I := by
    ext i j
    simp [rect,Y,i.property,j.property]
  rw [hY]
  refine (rect_le Y).trans (norm_of_entries hk ?_)
  intro i j
  rw [show Y i j = _ from Matrix.of_apply _ _ _]
  split
  · next h' => exact h i h'.1 j h'.2
  simpa using hk

namespace Groups

theorem diag_iff : G.diag X = X ↔ ∀ i j, G.group i ≠ G.group j → X i j = 0 := by
  constructor
  · intro h i j h'
    simpa [diag,h'] using congrArg (fun Z : Mat n => Z i j) h.symm
  intro h
  ext i j
  simp only [diag,of_apply]
  split
  · rfl
  exact (h _ _ ‹_›).symm

@[simp] theorem diag_one (G : Groups n) : G.diag 1 = 1 :=
  diag_iff.mpr fun _ _ h => one_apply_ne fun e => h (congrArg _ e)

@[simp] theorem diag_zero (G : Groups n) : G.diag 0 = 0 := diag_iff.mpr fun _ _ _ => rfl

@[simp] theorem diag_diag (G : Groups n) (X : Mat n) : G.diag (G.diag X) = G.diag X :=
  diag_iff.mpr fun _ _ h => by simp [diag,h]

theorem diag_mul (hx : G.diag X = X) (hy : G.diag Y = Y) : G.diag (X*Y) = X*Y := by
  apply diag_iff.mpr
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h' : G.group i = G.group k
  · rw [diag_iff.mp hy k j (h' ▸ h),mul_zero]
  rw [diag_iff.mp hx i k h',zero_mul]

theorem diag_inv (hx : G.diag X = X) (hd : X.det ≠ 0) : G.diag X⁻¹ = X⁻¹ := by
  let _ := Matrix.invertibleOfIsUnitDet X (isUnit_iff_ne_zero.mpr hd)
  have ht : X.BlockTriangular G.group := fun _ _ h => diag_iff.mp hx _ _ (ne_of_gt h)
  apply diag_iff.mpr
  intro i j h
  rcases lt_or_gt_of_ne h with hl|hl
  · exact (lower_of_diag hx).inv hd i j hl
  exact Matrix.blockTriangular_inv_of_blockTriangular ht hl

theorem diag_add (G : Groups n) (X Y : Mat n) :
    G.diag (X+Y) = G.diag X + G.diag Y := by
  ext i j
  by_cases h : G.group i = G.group j <;> simp [diag,h]

theorem diag_sub (G : Groups n) (X Y : Mat n) :
    G.diag (X-Y) = G.diag X - G.diag Y := by
  ext i j
  by_cases h : G.group i = G.group j <;> simp [diag,h]

theorem diag_smul (G : Groups n) (x : ℝ) (X : Mat n) :
    G.diag (x • X) = x • G.diag X := by
  ext i j
  by_cases h : G.group i = G.group j <;> simp [diag,h]

def diagCLM (G : Groups n) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := G.diag
    map_add' := G.diag_add
    map_smul' := G.diag_smul }

theorem diag_le (G : Groups n) (X : Mat n) : ‖G.diag X‖ ≤ matrixCost n*‖X‖ := by
  apply norm_of_entries (norm_nonneg _)
  intro i j
  unfold diag
  rw [of_apply]
  split
  · exact entry_le _ _ _
  simp

def stableRows (G : Groups n) (I : Rows n) : Prop :=
  ∀ i ∈ I, ∀ j, G.group i = G.group j → j ∈ I

theorem part_stable (G : Groups n) (i : ℕ) : G.stableRows (G.part i) :=
  fun _ h _ e => mem_part.mpr (e.symm.trans (mem_part.mp h))

theorem head_stable (G : Groups n) (i : ℕ) : G.stableRows (G.headRows i) :=
  fun _ h _ e => mem_head.mpr (e ▸ mem_head.mp h)

theorem tail_stable (G : Groups n) (i : ℕ) : G.stableRows (G.tailRows i) :=
  fun _ h _ e => mem_tail.mpr (e ▸ mem_tail.mp h)

theorem stableRows.left (h : G.stableRows I) (hx : G.diag X = X) (Y : Mat n) (J : Rows n) :
    rect (X*Y) I J = rect X I I * rect Y I J :=
  rect_product _ _ _ _ _ (fun i hi _ _ k hk => by
    rw [diag_iff.mp hx i k (fun e => hk (h i hi k e)),zero_mul])

theorem stableRows.right (h : G.stableRows I) (hy : G.diag Y = Y) (X : Mat n) (J : Rows n) :
    rect (X*Y) J I = rect X J I * rect Y I I :=
  rect_product _ _ _ _ _ (fun _ _ i hi k hk => by
    rw [diag_iff.mp hy k i (fun e => hk (h i hi k e.symm)),mul_zero])

theorem stableRows.invert (h : G.stableRows I) (hx : G.diag X = X) (hd : X.det ≠ 0) :
    (rect X I I).det ≠ 0 ∧ (rect X I I)⁻¹ = rect X⁻¹ I I := by
  have hr : rect X I I * rect X⁻¹ I I = 1 := by
    rw [← h.left hx,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),rect_unit]
  exact ⟨det_ne_zero_of_right_inverse hr,inv_eq_right_inv hr⟩

theorem block_mul (hx : G.diag X = X) (Y : Mat n) (i : ℕ) :
    block G (X*Y) i = block G X i * block G Y i := (G.part_stable i).left hx _ _

theorem block_inv (hx : G.diag X = X) (hd : X.det ≠ 0) (i : ℕ) :
    (block G X i)⁻¹ = block G X⁻¹ i := ((G.part_stable i).invert hx hd).2

theorem block_det (hx : G.diag X = X) (hd : X.det ≠ 0) (i : ℕ) :
    (block G X i).det ≠ 0 := ((G.part_stable i).invert hx hd).1

theorem block_diag (G : Groups n) (X : Mat n) (i : ℕ) : block G (G.diag X) i = block G X i := by
  ext j k
  simp [block,rect,diag,group_part]

end Groups
end Crossing
