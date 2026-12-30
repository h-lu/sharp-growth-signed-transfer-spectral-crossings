module

public import Proofs.Evolution

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {a b t x : ℝ} {A : Path n} {ε : ℝ}

/-- Complex conjugation entry by entry, as a real linear operator. -/
def conjugate (n : ℕ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := (starRingEnd ℂ).mapMatrix
    map_add' := (starRingEnd ℂ).mapMatrix.map_add
    map_smul' := by
      intro c M
      ext i j
      exact Complex.conjCLE.map_smul c (M i j) }

theorem conjugate_fixed (M : Mat n) : conjugate n M = M ↔ realMat M := by
  constructor
  · intro h i j
    exact Complex.conj_eq_iff_im.mp (congrArg (fun B : Mat n => B i j) h)
  · intro h
    ext i j
    exact Complex.conj_eq_iff_im.mpr (h i j)

theorem conjugate_mul (B C : Mat n) :
    conjugate n (B * C) = conjugate n B * conjugate n C :=
  (starRingEnd ℂ).mapMatrix.map_mul _ _

open Volterra

theorem U_real (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ)
    (hr : ∀ y ∈ Icc a b, realMat (A y)) : realMat (U A ε x t) := by
  have he := evolves_U hab hA ht ε
  have hcon : Evolves A ε a b (fun y => conjugate n (U A ε y t)) := by
    refine ⟨(conjugate n).lipschitzWith.comp_absolutelyContinuousOnInterval he.1, ?_⟩
    filter_upwards [he.2, ae_restrict_mem measurableSet_Icc] with y hy hy'
    have hd := (conjugate n).hasFDerivAt.comp_hasDerivAt y hy
    rw [map_smul, conjugate_mul, (conjugate_fixed _).mpr (hr _ hy')] at hd
    exact hd
  apply (conjugate_fixed _).mp
  apply hcon.unique he hab hA ht _ hx
  rw [U_self hA ht]
  exact (starRingEnd ℂ).mapMatrix.map_one

theorem fundamentalMatrix (n : ℕ) (a b ε : ℝ) (A : Path n)
    (hab : a ≤ b) (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) :
    fundamental A ε a b := by
  -- The series argument itself even works at the totalized inverse of zero.
  clear he
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA
  intro t ht
  have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have heU := evolves_U hab hi ht' ε
  have h1 := U_self hi ht' ε
  refine ⟨⟨h1, heU⟩, ?_, ?_⟩
  · intro Z hZ x hx
    exact Evolves.unique hZ.2 heU hab hi ht' (hZ.1.trans h1.symm) (by rwa [uIcc_of_le hab])
  · intro x hx
    have hx' : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hprod := U_mul_reverse hab hi ht' hx' ε
    refine ⟨norm_summable hi ht' hx' ε, U_integral hi ht' hx' ε,
      fun hc => deriv_U hab hc ht hx ε, U_real hab hi ht' hx' ε,
      Matrix.det_ne_zero_of_right_inverse hprod, (Matrix.inv_eq_right_inv hprod).symm, ?_⟩
    intro z hz
    exact U_compose hab hi ht' (by rwa [uIcc_of_le hab]) hx' ε

end Crossing

