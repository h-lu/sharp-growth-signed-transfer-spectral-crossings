module

public import Proofs.Sigma
public import Proofs.Additive

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ} {r s : ℝ} {A B : Mat n}

theorem additive_diagonal (j : ℕ) (d : Fin n → ℂ) :
    additive j (Matrix.diagonal d) = Matrix.diagonal (fun I : Index n j => ∑ i, d (I i)) := by
  rw [additive_eq]
  have h (z : ℂ) : (1 : Mat n) + z • Matrix.diagonal d =
      Matrix.diagonal (fun i => 1+z*d i) := by
    ext i k
    by_cases he : i = k <;> simp [he]
  ext I J
  have hd := (getEntry I J).hasFDerivAt.comp_hasDerivAt 0 (wedge_deriv j (Matrix.diagonal d))
  change HasDerivAt (fun z : ℂ => wedge j ((1 : Mat n) + z • Matrix.diagonal d) I J)
    (additiveMap n j (Matrix.diagonal d) I J) 0 at hd
  simp only [h, wedge_diagonal] at hd
  by_cases he : I = J
  · subst J
    simp only [Matrix.diagonal_apply_eq] at hd ⊢
    apply hd.unique
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0:ℂ))
      (f := fun i : Fin j => fun z : ℂ => 1 + z*d (I i)) (f' := fun i => d (I i))
      (fun i _ => by simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (d (I i))).const_add 1)
    simpa using hprod
  · simp only [Matrix.diagonal_apply_ne _ he] at hd ⊢
    exact hd.unique (hasDerivAt_const _ _)

theorem inner_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : Vect ι) :
    inner ℝ v (act (Matrix.diagonal d) v) = ∑ i, (d i).re * ‖v i‖^2 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (v i) ((Matrix.diagonal d *ᵥ v.ofLp) i) = _
  rw [Matrix.mulVec_diagonal,real_inner_eq_re_inner ℂ]
  simp only [RCLike.inner_apply,RCLike.re_to_complex, mul_assoc, mul_comm (v i) (conj _),
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

/-- Pointwise bound for the logarithmic norm of the additive compound. -/
def Dissipates (j : ℕ) (A : Mat n) (r : ℝ) : Prop :=
  ∀ v : Exterior n j, inner ℝ v (act (additive j A) v) ≤ r * ‖v‖^2

theorem Dissipates.mono (h : Dissipates j A r) (hr : r ≤ s) : Dissipates j A s :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

theorem dissipates_diagonal (j : ℕ) (d : Fin n → ℂ) :
    Dissipates j (Matrix.diagonal d) (sigma j (Matrix.diagonal d)) := by
  intro v
  rw [additive_diagonal,inner_diagonal,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  rw [Complex.re_sum]
  exact mul_le_mul_of_nonneg_right ((labels_diagonal d).sum_le I I.injective) (sq_nonneg _)

theorem Dissipates.add (ha : Dissipates j A r) (hb : Dissipates j B s) :
    Dissipates j (A+B) (r+s) := by
  intro v
  rw [additive_eq,map_add,act,map_add,LinearMap.add_apply,inner_add_right,add_mul]
  simpa only [additive_eq,act] using add_le_add (ha v) (hb v)

theorem Dissipates.smul (ha : Dissipates j A r) (hs : 0 ≤ s) :
    Dissipates j (s • A) (s*r) := by
  intro v
  have h : additive j (s • A) = s • additive j A := by
    rw [additive_eq,additive_eq]
    exact (additiveMap n j).map_smul_of_tower s A
  rw [h,smul_act,real_inner_smul_right,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha v) hs


def compoundCost (n : ℕ) := 1 + ∑ j ∈ Finset.range (n+1), ‖additiveMap n j‖

theorem compoundCost_pos (n : ℕ) : 0 < compoundCost n := by unfold compoundCost; positivity

theorem additive_le (A : Mat n) (hj : j ≤ n) :
    ‖additive j A‖ ≤ compoundCost n * ‖A‖ := by
  rw [additive_eq]
  apply ((additiveMap n j).le_opNorm A).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_add_of_nonneg_of_le zero_le_one
  exact Finset.single_le_sum (f := fun k => ‖additiveMap n k‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem dissipates_norm (A : Mat n) (hj : j ≤ n) :
    Dissipates j A (compoundCost n * ‖A‖) := by
  intro v
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  calc
    _ ≤ ‖v‖ * (compoundCost n * ‖A‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans
        (mul_le_mul_of_nonneg_right (additive_le A hj) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem Dissipates.perturb (ha : Dissipates j A r) (hj : j ≤ n) (hb : ‖B - A‖ ≤ s) :
    Dissipates j B (r + compoundCost n * s) := by
  have hh := ha.add (dissipates_norm (B-A) hj)
  rw [add_sub_cancel] at hh
  exact hh.mono (add_le_add_right (mul_le_mul_of_nonneg_left hb (compoundCost_pos n).le) _)

theorem near_diagonal {d : Fin n → ℂ} (hp : paired (Matrix.diagonal d) A r)
    (hb : ‖B - Matrix.diagonal d‖ ≤ s) (hj : j ≤ n) :
    Dissipates j B (sigma j A + j*r + compoundCost n*s) :=
  ((dissipates_diagonal j d).mono (hp.sigma_le hj)).perturb hj hb

end Crossing
