module

public import Proofs.RowSpectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

namespace Groups

def cutEquiv (G : Groups n) (i : ℕ) : ↥(G.headRows i) ⊕ ↥(G.tailRows i) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ =>
    mem_tail.trans (not_le.symm.trans (not_congr mem_head.symm))))).trans
    (Equiv.sumCompl (· ∈ G.headRows i))

theorem charpoly_cut (hd : G.diag X = X) (i : ℕ) :
    X.charpoly = (rect X (G.headRows i) (G.headRows i)).charpoly *
      (rect X (G.tailRows i) (G.tailRows i)).charpoly := by
  let e := G.cutEquiv i
  let B := Matrix.reindex e.symm e.symm X
  have h : B.toBlocks₂₁ = 0 := by
    ext k l
    exact diag_iff.mp hd k.val l.val (ne_of_gt
      ((mem_head.mp l.property).trans_lt (mem_tail.mp k.property)))
  rw [← Matrix.charpoly_reindex e.symm X]
  change B.charpoly = _
  rw [← Matrix.fromBlocks_toBlocks B,h,Matrix.charpoly_fromBlocks_zero₂₁]
  rfl

theorem diag_star (hd : G.diag X = X) : G.diag Xᴴ = Xᴴ :=
  diag_iff.mpr fun k l h => by simp [diag_iff.mp hd l k (Ne.symm h)]

theorem rect_star (X : Mat n) (I J : Rows n) : rect Xᴴ I J = (rect X J I)ᴴ := rfl

theorem rowSV_cut (hd : G.diag X = X) (i : ℕ) :
    rowSV X = rowSV (rect X (G.headRows i) (G.headRows i)) +
      rowSV (rect X (G.tailRows i) (G.tailRows i)) := by
  rw [rowSV,charpoly_cut (diag_mul hd (diag_star hd)) i,
    (G.head_stable i).left hd,(G.tail_stable i).left hd,rect_star,rect_star,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
    Multiset.map_add]
  rfl

theorem vol_cut (hd : G.diag X = X) (hx : (rect X (G.headRows i) (G.headRows i)).det ≠ 0)
    (h : ‖rect X (G.tailRows i) (G.tailRows i)‖ * ‖(rect X (G.headRows i) (G.headRows i))⁻¹‖ ≤ 1) :
    vol (G.q i) X = ‖(rect X (G.headRows i) (G.headRows i)).det‖ := by
  rw [← rect_prod]
  apply volume_split (rowSV_cut hd i) (by rw [rowSV_card,Fintype.card_coe]; rfl)
  intro u hu v hv
  have hi := rowSV_lower hu (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx))
  have hp : 0 < ‖(rect X (G.headRows i) (G.headRows i))⁻¹‖ :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hi)
      (rowSV_pos hu (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx))).le
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ hi
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (rowSV_le hv) hp.le).trans h

theorem gram_rect (X : Mat n) (I : Rows n) :
    rect (X * Xᴴ) I I = rows X I * (rows X I)ᴴ := by
  ext k l
  rfl

theorem rowSV_parts (hG : G.valid) (h : G.diag (X * Xᴴ) = X * Xᴴ) :
    rowSV X = ∑ i ∈ Finset.range G.count, rowSV (rows X (G.part i)) := by
  change (roots (X*Xᴴ)).map (fun z => Real.sqrt z.re) = _
  rw [roots_blocks hG h,Multiset.map_bind]
  simp only [block,gram_rect,rowSV]
  rfl

end Groups
end Crossing

