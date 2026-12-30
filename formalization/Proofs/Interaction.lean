module

public import Proofs.Backward

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Interaction
open Volterra

variable {n : ℕ} {A B : Path n} {a b t x ε : ℝ} {ζ : ℂ}

/-- Exterior transport in the two directions from the same anchor. -/
def forward (B : Path n) (ε : ℝ) (j : ℕ) (t u : ℝ) :=
  wedge j (U B ε u t)
def reverse (B : Path n) (ε : ℝ) (j : ℕ) (t u : ℝ) :=
  wedge j (backward B ε t u)

theorem forward_ac (hab : a ≤ b) (hB : IntervalIntegrable B volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) :
    AbsolutelyContinuousOnInterval (forward B ε j t) a b :=
  ac_smooth (g := wedge (n := n) j) ((wedge_smooth n j).restrict_scalars ℝ) (evolves_U hab hB ht ε).1

theorem reverse_ac (hab : a ≤ b) (hB : IntervalIntegrable B volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) :
    AbsolutelyContinuousOnInterval (reverse B ε j t) a b :=
  ac_smooth (g := wedge (n := n) j) ((wedge_smooth n j).restrict_scalars ℝ) (backward_ac hab hB ht ε)

theorem forward_deriv (hab : a ≤ b) (hB : IntervalIntegrable B volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) :
    ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt (forward B ε j t)
      (ε⁻¹ • (additive j (B u) * forward B ε j t u)) u := by
  filter_upwards [(evolves_U hab hB ht ε).2] with u hu
  rw [forward, ← fderiv_wedge_mul]
  exact deriv_wedge_path j hu

theorem reverse_deriv (hab : a ≤ b) (hB : IntervalIntegrable B volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) :
    ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt (reverse B ε j t)
      ((-ε⁻¹) • (reverse B ε j t u * additive j (B u))) u := by
  filter_upwards [backward_deriv hab hB ht ε] with u hu
  rw [reverse, ← fderiv_wedge_mul_right]
  exact deriv_wedge_path j hu

theorem forward_reverse (hab : a ≤ b) (hB : IntervalIntegrable B volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) (j : ℕ) :
    forward B ε j t x * reverse B ε j t x = 1 := by
  rw [forward, reverse, backward_eq hab hB ht hx, ← wedge_mul,
    U_mul_reverse hab hB ht hx, wedge_one]

theorem forward_anchor (hB : IntervalIntegrable B volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) : forward B ε j t t = 1 := by
  rw [forward, U_self hB ht, wedge_one]

theorem interp_int (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ζ : ℂ) :
    IntervalIntegrable (interp A B ζ) volume a b :=
  hB.add ((hA.sub hB).smul ζ)

/-- The signed generator after exact removal of the background evolution. -/
def generator (A B : Path n) (ε : ℝ) (j : ℕ) (t u : ℝ) : Compound n j :=
  reverse B ε j t u * additive j (A u - B u) * forward B ε j t u

def relative (A B : Path n) (ε : ℝ) (j : ℕ) (t : ℝ) (ζ : ℂ) (u : ℝ) :=
  reverse B ε j t u * forward (interp A B ζ) ε j t u

theorem generator_int (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) :
    IntervalIntegrable (generator A B ε j t) volume a b := by
  have hd : IntervalIntegrable (fun u => additive j (A u - B u)) volume a b := by
    simp only [additive_eq]
    exact intervalIntegrable_iff.mpr ((additiveMap n j).integrableOn_comp (hA.sub hB).def')
  exact (hd.continuousOn_mul (reverse_ac hab hB ht ε j).continuousOn).mul_continuousOn
    (forward_ac hab hB ht ε j).continuousOn

theorem relative_ac (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) (ζ : ℂ) :
    AbsolutelyContinuousOnInterval (relative A B ε j t ζ) a b :=
  ac_mul (reverse_ac hab hB ht ε j) (forward_ac hab (interp_int hA hB ζ) ht ε j)

theorem relative_anchor (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) (ζ : ℂ) :
    relative A B ε j t ζ t = 1 := by
  rw [relative, forward_anchor (interp_int hA hB ζ) ht, reverse, backward_eq hab hB ht ht,
    U_self hB ht, wedge_one, mul_one]


theorem relative_deriv (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ht : t ∈ uIcc a b) (ε : ℝ) (j : ℕ) (ζ : ℂ) :
    ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt (relative A B ε j t ζ)
      (ε⁻¹ • ((ζ • generator A B ε j t u) * relative A B ε j t ζ u)) u := by
  filter_upwards [reverse_deriv hab hB ht ε j, forward_deriv hab (interp_int hA hB ζ) ht ε j,
    ae_restrict_mem measurableSet_Icc] with u hr hf hu
  have hi := forward_reverse hab hB ht (show u ∈ uIcc a b by rwa [uIcc_of_le hab]) ε j
  have ha : additive j (interp A B ζ u) =
      additive j (B u) + ζ • additive j (A u - B u) := by
    simp only [additive_eq, interp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul]
  have hd := hr.mul hf
  rw [ha, smul_mul_assoc, neg_smul, mul_smul_comm, ← smul_neg, ← smul_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, neg_add_cancel_left] at hd
  unfold generator relative
  rw [smul_mul_assoc, Matrix.mul_assoc (_ * _) (forward _ _ _ _ _),
    ← Matrix.mul_assoc (forward _ _ _ _ _) (reverse _ _ _ _ _) _, hi, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul ζ]
  exact hd

end Interaction
end Crossing

