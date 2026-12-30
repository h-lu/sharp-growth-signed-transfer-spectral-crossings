module

public import Proofs.PolynomialBackground

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}

theorem scalar_majorant (C t : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => C*(y-t)^(k+1)/((k+1).factorial:ℝ))
      (C*(x-t)^k/(k.factorial:ℝ)) x := by
  convert ((((hasDerivAt_id' x).sub_const t).pow (k+1)).const_mul C).div_const
      ((k+1).factorial:ℝ) using 1
  simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

/-- Uniform bound in terms of the oscillation of the highest derivative on a cell.
All derivatives are computed on the original interval, also at mesh points. -/
theorem taylor_oscillation (ha : ContDiffOn ℝ k A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b)
    (ho : ∀ y ∈ Icc t x, ‖iteratedDerivWithin k A (Icc a b) y -
      iteratedDerivWithin k A (Icc a b) t‖ ≤ C) :
    ‖A x - taylorWithinEval A k (Icc a b) t x‖ ≤ C*(x-t)^k/(k.factorial:ℝ) := by
  induction k generalizing x A with
  | zero =>
    simpa using ho x (right_mem_Icc.mpr hx.1)
  | succ k ih =>
    rcases hx.1.eq_or_lt with h|h
    · simp [h]
    have hs := Icc_subset_Icc ht.1 hx.2
    have hd := uniqueDiffOn_Icc (ht.1.trans_lt (h.trans_le hx.2))
    have hc := ha.derivWithin (m := k) hd (by simp)
    let E := fun y => A y - taylorWithinEval A (k+1) (Icc a b) t y
    let G := fun y => derivWithin A (Icc a b) y -
      taylorWithinEval (derivWithin A (Icc a b)) k (Icc a b) t y
    have he : ContinuousOn E (Icc t x) := (ha.continuousOn.mono hs).sub
      ((show Differentiable ℝ (taylorWithinEval A (k+1) (Icc a b) t) from
        fun _ => (hasDerivAt_taylorWithinEval_succ _ _).differentiableAt).continuous.continuousOn)
    have hg (y) (hy : y ∈ Ico t x) : HasDerivWithinAt E (G y) (Ici y) y := by
      have hu := hs (Ico_subset_Icc_self hy)
      have hh := (ha.differentiableOn (by simp) y hu).hasDerivWithinAt
      exact (hh.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hy.2) (Icc_subset_Icc hu.1 hx.2))).sub
          (hasDerivAt_taylorWithinEval_succ _ _).hasDerivWithinAt
    have h₁ (y) (hy : y ∈ Ico t x) : ‖G y‖ ≤ C*(y-t)^k/(k.factorial:ℝ) := by
      apply ih hc ⟨hy.1,hy.2.le.trans hx.2⟩
      intro z hz
      rw [← iteratedDerivWithin_succ']
      exact ho z (Icc_subset_Icc_right hy.2.le hz)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary he hg
      (by simp [E]) (scalar_majorant C t k) h₁ (right_mem_Icc.mpr h.le)

theorem taylor_poly (A : Path n) (k : ℕ) (a b t l r : ℝ) :
    polyOn k l r (taylorWithinEval A k (Icc a b) t) := by
  intro i j
  let p (m : ℕ) : Polynomial ℂ :=
    Polynomial.C ((m.factorial:ℂ)⁻¹) * (Polynomial.X - Polynomial.C (t:ℂ))^m *
      Polynomial.C (iteratedDerivWithin m A (Icc a b) t i j)
  refine ⟨∑ m ∈ Finset.range (k+1), p m,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,add_zero]
    apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_C,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,
      mul_one,zero_add]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  intro x _
  simp only [taylor_within_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_sub,Polynomial.eval_finsetSum,p,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X]

end Frozen
end Crossing
