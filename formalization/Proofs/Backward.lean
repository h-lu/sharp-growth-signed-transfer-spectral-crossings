module

public import Proofs.Additive

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {A B : Path n} {a b t x ε : ℝ}

theorem ac_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => (f t, g t)) a b := by
  have h₁ := (ContinuousLinearMap.inl ℝ E F).lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have h₂ := (ContinuousLinearMap.inr ℝ E F).lipschitzWith.comp_absolutelyContinuousOnInterval hg
  apply (h₁.add h₂).congr
  intro u _
  change (f u, (0 : F)) + ((0 : E), g u) = _
  simp

theorem ac_mul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
    {f g : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f t * g t) a b :=
  ac_smooth (g := fun p : E × E => p.1 * p.2) (contDiff_fst.mul contDiff_snd) (ac_pair hf hg)

theorem ac_eq_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b)
    (hd : ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt f 0 u)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) : f x = f t := by
  rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hab] at hd
  obtain ⟨C, h⟩ := hf.const_of_ae_hasDerivAt_zero hd
  exact (h _ hx).trans (h _ ht).symm

def dual (A : Path n) : Path n := fun u => -star (A u)

theorem dual_int (hA : IntervalIntegrable A volume a b) :
    IntervalIntegrable (dual A) volume a b :=
  intervalIntegrable_iff.mpr
    (((starL' ℝ (A := Mat n)).toContinuousLinearMap.integrableOn_comp hA.def').neg)

def backward (A : Path n) (ε t u : ℝ) := star (U (dual A) ε u t)

open Volterra

theorem backward_ac (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) :
    AbsolutelyContinuousOnInterval (backward A ε t) a b :=
  (starL' ℝ (A := Mat n)).toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval
    (evolves_U hab (dual_int hA) ht ε).1

theorem backward_deriv (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) :
    ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt (backward A ε t)
      ((-ε⁻¹) • (backward A ε t u * A u)) u := by
  filter_upwards [(evolves_U hab (dual_int hA) ht ε).2] with u hu
  simpa only [backward, dual, star_smul, star_trivial, star_mul, star_neg,
    star_star, mul_neg, smul_neg, neg_smul] using! hu.star

theorem backward_eq (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    backward A ε t x = U A ε t x := by
  have h₁ := backward_ac hab hA ht ε
  have h₂ := evolves_U hab hA ht ε
  have hprod : backward A ε t x * U A ε x t = 1 := by
    rw [ac_eq_of_deriv_zero (ac_mul h₁ h₂.1) hab _ ht hx]
    · simp only [backward, U_self (dual_int hA) ht, U_self hA ht, star_one, one_mul]
    · filter_upwards [backward_deriv hab hA ht ε, h₂.2] with u h h'
      simpa only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul, neg_mul, neg_add_cancel] using! h.mul h'
  exact (Matrix.inv_eq_left_inv hprod).symm.trans
    (Matrix.inv_eq_right_inv (U_mul_reverse hab hA ht hx ε))

end Crossing

