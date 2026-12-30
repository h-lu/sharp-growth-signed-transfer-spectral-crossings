module

public import Proofs.BlockProduct

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {I J S : Rows n} {X Y Z : Mat n} {a b x ε K : ℝ}

open Matrix
section Reorder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem norm_sub_equiv (e : ι ≃ κ) (Z : Matrix κ κ ℂ) :
    ‖Z.submatrix e e‖ = ‖Z‖ := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : IsEmpty κ := Function.isEmpty e.symm
    rw [Subsingleton.elim (Z.submatrix e e) 0,Subsingleton.elim Z 0,norm_zero,norm_zero]
  | inr h =>
    have : Nonempty κ := h.map e
    exact le_antisymm (norm_minor Z e.injective e.injective) (by
      have hp : (Z.submatrix e e).submatrix e.symm e.symm = Z := by ext;simp
      exact (congrArg norm hp.symm).trans_le (norm_minor (Z.submatrix e e) e.symm.injective e.symm.injective))

end Reorder

def takeMat (I : Rows n) : Mat n →L[ℝ] Mat I.card :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Z => Matrix.reindex I.equivFin I.equivFin (rect Z I I)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem takeMat_apply (I : Rows n) (X : Mat n) :
    takeMat I X = (rect X I I).submatrix I.equivFin.symm I.equivFin.symm := rfl

theorem norm_takeMat (I : Rows n) (X : Mat n) :
    ‖takeMat I X‖ = ‖rect X I I‖ := norm_sub_equiv _ _

theorem takeMat_le [Nonempty I] (X : Mat n) : ‖takeMat I X‖ ≤ ‖X‖ :=
  (norm_takeMat I X).trans_le (rect_le X)

theorem det_takeMat (I : Rows n) (X : Mat n) : (takeMat I X).det = (rect X I I).det :=
  det_submatrix_equiv_self I.equivFin.symm (rect X I I)

theorem charpoly_takeMat (I : Rows n) (X : Mat n) :
    (takeMat I X).charpoly = (rect X I I).charpoly := charpoly_reindex I.equivFin (rect X I I)

@[simp] theorem takeMat_one (I : Rows n) : takeMat I 1 = 1 := by
  rw [takeMat_apply,rect_unit,submatrix_one _ I.equivFin.symm.injective]

theorem Groups.stableRows.mul (h : G.stableRows I) (hx : G.diag X = X) (Y : Mat n) :
    takeMat I (X*Y) = takeMat I X * takeMat I Y := by
  simp only [takeMat_apply,h.left hx,submatrix_mul_equiv]

theorem Groups.stableRows.mul' (h : G.stableRows I) (hy : G.diag Y = Y) (X : Mat n) :
    takeMat I (X*Y) = takeMat I X * takeMat I Y := by
  simp only [takeMat_apply,h.right hy,submatrix_mul_equiv]

theorem Groups.stableRows.inv (h : G.stableRows I) (hx : G.diag X = X) (hd : X.det ≠ 0) :
    (takeMat I X)⁻¹ = takeMat I X⁻¹ := by
  apply inv_eq_right_inv
  rw [← h.mul hx,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),takeMat_one]

namespace Groups
theorem valid.image (h : G.valid) : Finset.univ.image G.group = Finset.range G.count := by
  ext i
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_range]
  exact ⟨by rintro ⟨t,rfl⟩;exact h.group_lt t,h.2.2.2 i⟩

def partEquiv (G : Groups n) (i : ℕ) : ↥(G.part i) ≃ {t // G.group t = i} :=
  Equiv.subtypeEquivRight fun _ => mem_part

theorem part_charpoly (G : Groups n) (X : Mat n) (i : ℕ) :
    (X.toSquareBlock G.group i).charpoly = (block G X i).charpoly :=
  (charpoly_reindex (G.partEquiv i).symm _).symm

theorem charpoly (hG : G.valid) (hx : G.diag X = X) :
    X.charpoly = ∏ i ∈ Finset.range G.count, (block G X i).charpoly := by
  have ht : X.BlockTriangular G.group := fun _ _ h => diag_iff.mp hx _ _ (ne_of_gt h)
  rw [BlockTriangular.charpoly _ ht,hG.image]
  exact Finset.prod_congr rfl fun i _ => G.part_charpoly _ i

theorem roots_blocks (hG : G.valid) (hx : G.diag X = X) :
    roots X = (Finset.range G.count).val.bind fun i => (block G X i).charpoly.roots := by
  rw [roots,charpoly hG hx,Polynomial.roots_prod]
  rw [← charpoly hG hx]
  exact X.charpoly_monic.ne_zero

theorem roots_le (hG : G.valid) (hx : G.diag X = X) (hi : i < G.count) :
    roots (takeMat (G.part i) X) ≤ roots X := by
  rw [roots_blocks hG hx,roots,charpoly_takeMat]
  exact Multiset.le_bind (Finset.range G.count).val (f := fun k => (block G X k).charpoly.roots)
    (x := i) (Finset.mem_range.mpr hi)

end Groups
end Crossing
