module

public import Proofs.ReplaceEstimates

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

theorem proj_idem (h : X.det ≠ 0) (I : Rows n) :
    projection X I * projection X I = projection X I := by
  rw [projection,← Matrix.mul_assoc,Matrix.mul_assoc (pseudo (rows X I)),
    pseudo_right (prefix_gram_unit I h),Matrix.mul_one]

theorem complement_le (h : X.det ≠ 0) (G : Groups n) (i : ℕ) :
    ‖1 - priorProjection G X i‖ ≤ 1 := by
  let Q := priorProjection G X i
  have hQ : Q*Q = Q := proj_idem h (G.before i)
  have hs : star (1-Q) = 1-Q := by rw [star_sub,star_one, Matrix.star_eq_conjTranspose,prior_self]
  have hd : (1-Q) * (1-Q) = 1-Q := by rw [mul_sub,mul_one,sub_mul,one_mul,hQ,sub_self,sub_zero]
  have he := CStarRing.norm_self_mul_star (x := 1-Q)
  rw [hs,hd] at he
  by_contra! hn
  change 1 < ‖1-Q‖ at hn
  nlinarith

theorem complement_rows (h : X.det ≠ 0) (hs : ∀ a ∈ I, G.group a < i) :
    rows X I * (1-priorProjection G X i) = 0 := by
  rw [Matrix.mul_sub,Matrix.mul_one,← rows_mul,sub_eq_zero]
  ext k l
  exact (prior_row G h _ l i (hs _ k.property)).symm

theorem complement_pseudo (h : X.det ≠ 0) (hs : ∀ a ∈ I, G.group a < i) :
    (1-priorProjection G X i) * pseudo (rows X I) = 0 := by
  have hc := congrArg Matrix.conjTranspose (complement_rows h hs)
  rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,prior_self,conjTranspose_zero] at hc
  rw [pseudo,← Matrix.mul_assoc,hc,Matrix.zero_mul]

theorem rows_residual (G : Groups n) (X : Mat n) (i : ℕ) :
    rows (residualRows G X) (G.part i) = rows X (G.part i) * (1 - priorProjection G X i) := by
  rw [← rows_mul]
  ext a b
  simp [rows,residualRows,Groups.group_part]

theorem rem_project (h : X.det ≠ 0) (hs : ∀ a ∈ I, G.group a < i) :
    rows (residualRows G X) (G.part i) = rows (rem X I) (G.part i) * (1 - priorProjection G X i) := by
  rw [rows_residual,rem,rows_mul,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
    projection,Matrix.mul_assoc,complement_rows h hs,Matrix.mul_zero,sub_zero]

theorem orth_prev (h : X.det ≠ 0) (he : G.group b₁ < G.group a₁) :
    (residualRows G X * Xᴴ) a₁ b₁ = 0 := by
  let I := G.before (G.group a₁)
  have hc := congrArg Matrix.conjTranspose
    (complement_rows (I := I) h (i := G.group a₁) (fun _ hx => Groups.mem_before.mp hx))
  rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,prior_self,conjTranspose_zero] at hc
  have hh : X * (1 - priorProjection G X (G.group a₁)) * (rows X I)ᴴ = 0 := by
    rw [Matrix.mul_assoc,hc,Matrix.mul_zero]
  exact congrArg (fun Z : Matrix (Fin n) I ℂ => Z a₁ ⟨b₁,Groups.mem_before.mpr he⟩) hh

theorem gram_below (h : X.det ≠ 0) (he : G.group b₁ < G.group a₁) :
    (residualRows G X * (residualRows G X)ᴴ) a₁ b₁ = 0 := by
  let R := residualRows G X
  let W := R * X⁻¹
  have he' : R = W * X := (Matrix.nonsing_inv_mul_cancel_right X R
    (isUnit_iff_ne_zero.mpr h)).symm
  change (R * Rᴴ) a₁ b₁ = 0
  rw [show R * Rᴴ = R * (W*X)ᴴ by rw [← he']]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (G.group k) (G.group a₁) with hk|hk
  · rw [show (R*Xᴴ) a₁ k = 0 from orth_prev h hk,zero_mul]
  rw [Matrix.conjTranspose_apply,show W b₁ k = 0 from (elimination_lower G h).lower _ _
    (he.trans_le hk),star_zero,mul_zero]

theorem gram_diag_blocks (G : Groups n) (h : X.det ≠ 0) :
    G.diag (residualRows G X * (residualRows G X)ᴴ) =
      residualRows G X * (residualRows G X)ᴴ := by
  apply Groups.diag_iff.mpr
  intro a b hab
  rcases hab.lt_or_gt with he|he
  · have hh := congrArg star (gram_below h he)
    simpa [← Matrix.conjTranspose_apply] using hh
  exact gram_below h he


theorem pseudo_above (h : X.det ≠ 0) (ha : G.group a₁ ≤ i)
    (k : G.headRows i) :
    (residualRows G X * pseudo (rows X (G.headRows i))) a₁ k =
    (residualRows G X * X⁻¹) a₁ k.val := by
  let W := residualRows G X * X⁻¹
  let I := G.headRows i
  have hW : W * X = residualRows G X :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)
  have he : ∀ l, l ∈ I →
      (X * pseudo (rows X I)) l k = (1 : Mat n) l k.val := by
    intro l hl
    have hh := congrArg (fun C : Matrix I I ℂ => C ⟨l,hl⟩ k) (pseudo_right (prefix_gram_unit I h))
    change _ = (1 : Matrix I I ℂ) ⟨l,hl⟩ k at hh
    simpa only [Matrix.one_apply, Subtype.ext_iff] using! hh
  change (residualRows G X * pseudo (rows X I)) a₁ k = W a₁ k.val
  rw [← hW,Matrix.mul_assoc]
  conv_rhs => rw [← Matrix.mul_one W]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l ∈ I
  · rw [he l hl]
  have h' := lt_of_not_ge (mt (Groups.mem_head (G := G) (i := i)).mpr hl)
  rw [show W a₁ l = 0 from (elimination_lower G h).lower _ _ (ha.trans_lt h'),zero_mul,zero_mul]

theorem pseudo_below (h : X.det ≠ 0) (ha : i < G.group a₁) (k : G.headRows i) :
    (residualRows G X * pseudo (rows X (G.headRows i))) a₁ k = 0 := by
  have he := complement_pseudo (I := G.headRows i) h (i := G.group a₁)
    (fun _ hl => (Groups.mem_head.mp hl).trans_lt ha)
  have hh : X * (1-priorProjection G X (G.group a₁)) * pseudo (rows X (G.headRows i)) = 0 :=
    by rw [Matrix.mul_assoc,he,Matrix.mul_zero]
  exact congrArg (fun M : Matrix (Fin n) (G.headRows i) ℂ => M a₁ k) hh


theorem factor_eq (hG : G.valid) (h : X.det ≠ 0) (a : Fin n) (k : G.headRows i)
    (hk : G.group k.val = i) : factor X (G.headRows i) a k = lowerFactor G X a k.val := by
  let L := lowerFactor G X
  have he : L * residualRows G X = X := (lowerFactor_spec hG h).2.symm
  rw [show factor X (G.headRows i) =
    L * (residualRows G X * pseudo (rows X (G.headRows i))) by rw [← Matrix.mul_assoc,he];rfl]
  change _ = L a k.val
  conv_rhs => rw [← Matrix.mul_one L]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rcases le_or_gt (G.group l) i with hl|hl
  · rw [pseudo_above h hl,(elimination_lower G h) _ _ (hl.trans hk.ge)]
  have hn : l ≠ k.val := fun e => hl.ne' ((congrArg G.group e).trans hk)
  rw [pseudo_below h hl,Matrix.one_apply_ne hn]

theorem inv_entry (hG : G.valid) (h : X.det ≠ 0) (a : Fin n) (k : G.before (G.group a)) :
    (lowerFactor G X)⁻¹ a k.val = -factor X (G.before (G.group a)) a k := by
  let I := G.before (G.group a)
  have he : (lowerFactor G X)⁻¹ = residualRows G X * X⁻¹ := by
    rw [lowerFactor,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      ((residual_det hG h).trans_ne h))]
  rw [he]
  change (X * (1 - priorProjection G X (G.group a)) * X⁻¹) a k.val = _
  have hr : X * priorProjection G X (G.group a) = factor X I * rows X I :=
    (Matrix.mul_assoc _ _ _).symm
  rw [Matrix.mul_sub,Matrix.mul_one,hr,Matrix.sub_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_assoc,← rows_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.sub_apply]
  have hn : a ≠ k.val := fun he => (Groups.mem_before.mp k.property).ne (congrArg _ he.symm)
  rw [Matrix.one_apply_ne hn,zero_sub,Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [show rows (1 : Mat n) I k k.val = 1 from Matrix.one_apply_eq _,mul_one]
  · intro l _ hl
    have hn : l.val ≠ k.val := fun e => hl (Subtype.ext e)
    rw [show rows (1 : Mat n) I l k.val = 0 from Matrix.one_apply_ne hn,mul_zero]
  simp

end Replacement
end Crossing

