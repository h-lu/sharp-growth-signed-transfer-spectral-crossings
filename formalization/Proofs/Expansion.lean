module

public import Proofs.Rotation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {P : Mesh} {n : ℕ} {A : Path n} {a b t x : ℝ}

theorem Mesh.onInterval.cut_mono (hP : P.onInterval a b) :
    MonotoneOn P.cut (Icc 0 P.cells) := by
  apply monotoneOn_of_le_succ ordConnected_Icc
  intro i _ _ hi
  exact (hP.2.2 i hi.2).le

theorem Mesh.onInterval.le (hP : P.onInterval a b) : a ≤ b := by
  rw [← hP.1, ← hP.2.1]
  exact hP.cut_mono (left_mem_Icc.mpr (Nat.zero_le _))
    (right_mem_Icc.mpr (Nat.zero_le _)) (Nat.zero_le _)

theorem background_int (P : Mesh) (A : Path n) (a b : ℝ) :
    IntervalIntegrable (background P A) volume a b := by
  let f := fun i => (Ico (P.cut i) (P.cut (i+1))).indicator (fun _ => A (P.cut i))
  have he : background P A = ∑ i ∈ Finset.range P.cells, f i := by
    funext x
    rw [Finset.sum_apply, background]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x ∈ Ico (P.cut i) (P.cut (i+1)) <;> simp [f,h]
  rw [he]
  apply IntervalIntegrable.sum
  intro i _
  exact intervalIntegrable_iff.mpr
    ((intervalIntegrable_const (c := A (P.cut i))).def'.indicator measurableSet_Ico)

open Interaction

theorem family_series (P : Mesh) (ε : ℝ) (j : ℕ)
    (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ζ : ℂ) :
    HasSum (fun k : ℕ => ζ^k • fullCoeff A (background P A) ε j t k x)
      (family P A ε j x t ζ) :=
  full_series hab hA (background_int P A a b) ht hx ε j ζ

theorem identify_coeff (P : Mesh) (ε : ℝ) (j : ℕ)
    (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (k : ℕ) :
    coefficient P A ε j k x t = fullCoeff A (background P A) ε j t k x :=
  (entire_of_series (family_series P ε j hab hA ht hx)).2 k

theorem expansion_on_interval (P : Mesh) (ε : ℝ) (j : ℕ)
    (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) : ordered P A ε j x t := by
  have hs := family_series P ε j hab hA ht hx
  have hc := fun {y z : ℝ} (hy : y ∈ uIcc a b) (hz : z ∈ uIcc a b) =>
    identify_coeff P ε j hab hA hy hz
  refine ⟨(entire_of_series hs).1, fun ζ => ?_, ?_, fun k => ?_⟩
  · simp only [hc ht hx]
    exact hs ζ
  · rw [hc ht hx, fullCoeff_zero]
    rfl
  · rw [hc ht hx, fullCoeff_step hab hA (background_int P A a b) ht hx]
    apply congrArg (ε⁻¹ • ·)
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' := uIcc_subset_uIcc ht hx hu
    simp only [hc hu' hx, fullCoeff_zero, hc ht hu']

theorem expansion (n : ℕ) (a b ε : ℝ) (A : Path n) (P : Mesh) (he : 0 < ε)
    (hP : P.onInterval a b) (hA : ContinuousOn A (Icc a b)) :
    (∀ ζ : ℂ, fundamental (interp A (background P A) ζ) ε a b) ∧
    degrees n (fun j => intervalPairs a b (ordered P A ε j)) := by
  have hab := hP.le
  have hi : IntervalIntegrable A volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hA.integrableOn_Icc
  constructor
  · intro ζ
    exact fundamentalMatrix n a b ε _ hab he
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
        (interp_int hi (background_int P A a b) ζ))
  · intro j _ t ht x hx
    exact expansion_on_interval P ε j hab hi (mem_uIcc_of_le ht.1 ht.2)
      (mem_uIcc_of_le (ht.1.trans hx.1) hx.2)

end Crossing

