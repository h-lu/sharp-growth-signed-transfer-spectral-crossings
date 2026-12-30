module

public import Proofs.RowCuts

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

namespace Replacement
variable {a₁ b₁ : Fin n}

theorem row_product (hV : G.diag V = V) (X : Mat n) (i : ℕ) :
    rows (V*X) (G.part i) = block G V i * rows X (G.part i) := by
  ext a b
  change (V*X) a.val b = ∑ l : G.part i, V a.val l.val * X l.val b
  rw [Matrix.mul_apply, Finset.sum_coe_sort _ (fun l => V a.val l * X l b)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  rw [Groups.diag_iff.mp hV a.val l (by simp [Groups.group_part a]; exact Ne.symm (mt Groups.mem_part.mpr hl)),zero_mul]

theorem large_sv (hg : G.valid) (hX : X.det ≠ 0)
    (hV : G.diag V = V) (hv : V.det ≠ 0) (hi : i < G.count) (hj : j ≤ i)
    (hu : u ∈ rowSV (rows (V*residualRows G X) (G.part j))) :
    0 < u ∧ 1 ≤ ‖pseudo (rows X (G.headRows i))‖ * ‖(block G V j)⁻¹‖ * u := by
  let _ := hg.nonempty (hj.trans_lt hi)
  let I := G.headRows i
  let J := G.part j
  let e : ↥J → I := fun k => ⟨k.val,Groups.mem_head.mpr ((Groups.group_part k).trans_le hj)⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun k : I => k.val) h)
  let W := pseudo (rows X I)
  let R := residualRows G X
  have hr : rows R J * W * (selectMat e)ᴴ = 1 := by
    rw [mul_select]
    ext a b
    change (R * W) a.val (e b) = _
    have ha := (Groups.group_part a).trans_le hj
    rw [show (R * W) a.val (e b) = _ from pseudo_above hX ha (e b),
      (elimination_lower G hX) _ _ ((Groups.group_part a).trans (Groups.group_part b).symm).le]
    exact congrArg (fun D : Matrix J J ℂ => D a b)
      (Matrix.submatrix_one (fun k : J => k.val) Subtype.val_injective)
  let B := W * (selectMat e)ᴴ * (block G V j)⁻¹
  have hb : rows (V*R) (G.part j) * B = 1 := by
    rw [row_product hV]
    unfold B
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (rows R (G.part j)),← Matrix.mul_assoc (rows R (G.part j))]
    rw [show rows R (G.part j) * W * (selectMat e)ᴴ = 1 from hr, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Groups.block_det hV hv j))]
  have h₁ := rowSV_pos hu hb
  refine ⟨h₁,(rowSV_lower hu hb).trans (mul_le_mul_of_nonneg_right ?_ h₁.le)⟩
  apply (Matrix.l2_opNorm_mul _ _).trans
  exact mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans_eq
    (by rw [l2_opNorm_conjTranspose,select_norm he,mul_one])) (norm_nonneg _)

theorem small_sv (hX : X.det ≠ 0) (hV : G.diag V = V) (hj : i < j)
    (hv : v ∈ rowSV (rows (V*residualRows G X) (G.part j))) :
    v * ‖pseudo (rows X (G.headRows i))‖ ≤
      ‖block G V j‖ * (overhead n ^ 2 * quotient G X i) := by
  let I := G.headRows i
  have h : ∀ a ∈ I, G.group a < j := fun _ ha => (Groups.mem_head.mp ha).trans_lt hj
  have he : ∀ a ∈ G.part j, a ∉ I := fun a ha hb => (h _ hb).ne (Groups.mem_part.mp ha)
  apply (mul_le_mul_of_nonneg_right (rowSV_le hv) (norm_nonneg _)).trans
  rw [row_product hV,rem_project hX h]
  have hu : ‖rows (rem X I) (G.part j) * (1-priorProjection G X j)‖ ≤
      ‖rows (rem X I) (G.part j)‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (complement_le hX _ _))
  apply (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (product hX he) (norm_nonneg _)


theorem sv_quotient (hg : G.valid) (hX : X.det ≠ 0)
    (hV : G.diag V = V) (hd : V.det ≠ 0) (hj : j ≤ i) (hk : k ∈ Ioo i G.count)
    (hu : u ∈ rowSV (rows (V*residualRows G X) (G.part j)))
    (hv : v ∈ rowSV (rows (V*residualRows G X) (G.part k))) :
    0 < v ∧ v ≤ overhead n ^ 2 * quotient G X i * G.ratio V i * u := by
  have hp := (large_sv hg hX hV hd hk.2 le_rfl hv).1
  have hi := hk.1.trans hk.2
  obtain ⟨hu',ha⟩ := large_sv hg hX hV hd hi hj hu
  have hb := small_sv hX hV hk.1 hv
  have ht := late_bound hg hk.2 hk.1 V
  have hh := early_bound hg hV hd hi hj
  have hq : 0 ≤ overhead n ^ 2 * quotient G X i :=
    mul_nonneg (sq_nonneg _) (quotient_pos hX _ _).le
  refine ⟨hp,?_⟩
  let W := ‖pseudo (rows X (G.headRows i))‖
  calc
    _ ≤ v * (W * ‖(block G V j)⁻¹‖ * u) := le_mul_of_one_le_right hp.le ha
    _ = v * W * ‖(block G V j)⁻¹‖ * u := by ring
    _ ≤ ‖rect V (G.tailRows i) (G.tailRows i)‖ * (overhead n ^ 2 * quotient G X i) *
          ‖(rect V (G.headRows i) (G.headRows i))⁻¹‖ * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_right ht hq))
        hh (norm_nonneg _) (mul_nonneg (norm_nonneg _) hq)) hu'.le
    _ = _ := by unfold Groups.ratio;ring

theorem all_values (hg : G.valid) (hX : X.det ≠ 0) (hV : G.diag V = V) :
    rowSV (V * residualRows G X) =
      ∑ i ∈ Finset.range G.count, rowSV (rows (V * residualRows G X) (G.part i)) := by
  apply Groups.rowSV_parts hg
  rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc V]
  exact Groups.diag_mul (Groups.diag_mul hV (gram_diag_blocks G hX)) (Groups.diag_star hV)

end Replacement
end Crossing

