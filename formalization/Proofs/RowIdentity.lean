module

public import Proofs.Cofactor

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
namespace Replacement
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A B : Matrix ι κ ℂ} {H D : Matrix ι ι ℂ} {i : ι}

theorem residual_orth (h : IsUnit (A*Aᴴ).det) (B : Matrix ι κ ℂ) :
    (B - B * pseudo A * A) * Aᴴ = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,pseudo,
    Matrix.mul_assoc Aᴴ,Matrix.nonsing_inv_mul _ h,Matrix.mul_one,sub_self]

theorem projection_decomp (h : IsUnit (A*Aᴴ).det) (B : Matrix ι κ ℂ) :
    let D := B * pseudo A
    let E := B - D * A
    B*Bᴴ = D * (A*Aᴴ) * Dᴴ + E * Eᴴ := by
  intro D E
  have h₁ : E * Aᴴ = 0 := residual_orth h _
  have h₂ : A * Eᴴ = 0 := by
    simpa using congrArg Matrix.conjTranspose h₁
  calc
    _ = (D*A + E) * (D*A + E)ᴴ := by rw [show D*A + E = B by unfold E;abel]
    _ = _ := by
      rw [conjTranspose_add,conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
        Matrix.mul_assoc D A Eᴴ,h₂,Matrix.mul_zero,← Matrix.mul_assoc E,h₁,Matrix.zero_mul,
        add_zero,zero_add,← Matrix.mul_assoc,Matrix.mul_assoc D A]

theorem cofactor_congr (H : Matrix ι ι ℂ)
    (hd : ∀ j, j ≠ i → ∀ k, D j k = (1 : Matrix ι ι ℂ) j k) :
    (D * H * Dᴴ).adjugate i i = H.adjugate i i := by
  apply cofactor
  intro j hj k hk
  simp [Matrix.mul_apply,hd j hj,hd k hk,Matrix.one_apply]

theorem identity (h : IsUnit (A*Aᴴ).det)
    (hb : ∀ j, j ≠ i → ∀ k, B j k = A j k) :
    let D := B * pseudo A
    let E := B - D * A
    (B*Bᴴ).det = (A*Aᴴ).det *
      ((‖D i i‖^2 + (∑ j, ‖E i j‖^2)*(∑ j, ‖pseudo A j i‖^2) : ℝ) : ℂ) := by
  intro D E
  have hd : ∀ j, j ≠ i → ∀ k, D j k = (1 : Matrix ι ι ℂ) j k := by
    intro j hj k
    rw [← pseudo_right h]
    simp only [D,Matrix.mul_apply,hb j hj]
  have he : ∀ j, j ≠ i → ∀ k, E j k = 0 := by
    intro j hj k
    simp [E,Matrix.mul_apply,hb j hj,hd j hj,Matrix.one_apply]
  let Z := D * (A*Aᴴ) * Dᴴ
  have hm : ∀ j k, (B*Bᴴ) j k =
      if j = i ∧ k = i then Z j k + (E*Eᴴ) i i else Z j k := by
    intro j k
    rw [projection_decomp h]
    change (Z + E*Eᴴ) j k = _
    rw [Matrix.add_apply]
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k; simp
      simp [hk,Matrix.mul_apply,he k hk]
    simp [hj,Matrix.mul_apply,he j hj]
  have ha : ((A*Aᴴ)⁻¹) i i = ((∑ j, ‖pseudo A j i‖^2 : ℝ) : ℂ) := by
    have hh := gram_diag (pseudo A)ᴴ i
    rw [conjTranspose_conjTranspose,pseudo_gram h] at hh
    simpa using hh
  rw [det_bump Z _ _ hm,gram_diag,show Z.adjugate i i = _ from cofactor_congr (A*Aᴴ) hd,
    adj_eq h,Matrix.smul_apply,smul_eq_mul,ha]
  unfold Z
  rw [det_mul,det_mul,det_conjTranspose,det_row_one hd,Complex.star_def,
    mul_right_comm (D i i),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  ring


theorem comparison (h : IsUnit (A*Aᴴ).det)
    (hb : ∀ j, j ≠ i → ∀ k, B j k = A j k) (t : ℝ) (ht : 0 ≤ t)
    (hu : ‖(B*Bᴴ).det‖ ≤ t^2) :
    let D := B * pseudo A
    let E := B - D * A
    let w := Real.sqrt ‖(A*Aᴴ).det‖
    ‖D i i‖ ≤ t / w ∧ ∀ j k, ‖E i j‖ * ‖pseudo A k i‖ ≤ t / w := by
  intro D E w
  have hw : 0 < w := Real.sqrt_pos.mpr (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp h))
  let r := ∑ j, ‖E i j‖^2
  let s := ∑ j, ‖pseudo A j i‖^2
  have hr : 0 ≤ r := by unfold r;positivity
  have hs : 0 ≤ s := by unfold s;positivity
  have he : (B*Bᴴ).det = (A*Aᴴ).det * ((‖D i i‖^2 + r*s : ℝ) : ℂ) :=
    identity h hb
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hu
  have hsq : ‖D i i‖^2 + r*s ≤ (t/w)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm,
      show w^2 = ‖(A*Aᴴ).det‖ from Real.sq_sqrt (norm_nonneg _)]
    exact hu
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    ((le_add_of_nonneg_right (mul_nonneg hr hs)).trans hsq),?_⟩
  intro j k
  have hj : ‖E i j‖^2 ≤ r := Finset.single_le_sum (f := fun l => ‖E i l‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hk : ‖pseudo A k i‖^2 ≤ s := Finset.single_le_sum (f := fun l => ‖pseudo A l i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  exact (mul_le_mul hj hk (sq_nonneg _) hr).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans hsq)

end Replacement
end Crossing

