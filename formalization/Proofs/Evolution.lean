module

public import Proofs.Series

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {a b t x : ℝ} {A Y Z : Path n} {ε : ℝ}

theorem ac_const {E : Type*} [PseudoMetricSpace E] (c : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The differential equation without prescribing the value at any anchor. -/
def Evolves (A : Path n) (ε a b : ℝ) (Y : Path n) : Prop :=
  AbsolutelyContinuousOnInterval Y a b ∧
  ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt Y (ε⁻¹ • (A x * Y x)) x

open Volterra

theorem evolves_U (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) : Evolves A ε a b (fun x => U A ε x t) := by
  have hi := hA.mul_continuousOn (continuous_U hA ht ε)
  constructor
  · exact ((ac_const (1 : Mat n) a b).add
      ((primitive_ac hi ht).const_smul ε⁻¹)).congr fun _ hx => (U_integral hA ht hx ε).symm
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi.ae_hasDerivAt_integral] with x h hx
    have hN : uIcc a b ∈ 𝓝 x := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds hx.1 hx.2
    apply (((h (mem_of_mem_nhds hN) t ht).const_smul ε⁻¹).const_add
      (1 : Mat n)).congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    exact U_integral hA ht hy ε

theorem deriv_U (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) :
    HasDerivWithinAt (fun y => U A ε y t) (ε⁻¹ • (A x * U A ε x t)) (Icc a b) x := by
  have hc : ContinuousOn A (uIcc a b) := by rwa [uIcc_of_le hab]
  have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have he : ∀ y ∈ Icc a b, U A ε y t = 1 + ε⁻¹ • (∫ u in t..y, A u * U A ε u t) :=
    fun _ hy => U_integral hc.intervalIntegrable ht' (by rwa [uIcc_of_le hab]) ε
  have hF := hc.mul (continuous_U hc.intervalIntegrable ht' ε)
  have hint := hF.intervalIntegrable (μ := volume) |>.mono_set
    (uIcc_subset_uIcc ht' (show x ∈ uIcc a b by rwa [uIcc_of_le hab]))
  rw [uIcc_of_le hab] at hF
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) hint
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hF x hx)
  exact ((hd.const_smul ε⁻¹).const_add (1 : Mat n)).congr he (he x hx)

namespace Evolves

theorem sub (hY : Evolves A ε a b Y) (hZ : Evolves A ε a b Z) :
    Evolves A ε a b (Y - Z) := by
  refine ⟨hY.1.sub hZ.1, ?_⟩
  filter_upwards [hY.2, hZ.2] with u h₁ h₂
  simpa only [Pi.sub_apply, mul_sub, smul_sub] using h₁.sub h₂

theorem integral (hY : Evolves A ε a b Y) (hab : a ≤ b)
    (hA : IntervalIntegrable A volume a b) (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) :
    Y x - Y t = ε⁻¹ • (∫ u in t..x, A u * Y u) := by
  rw [← intervalIntegral.integral_smul]
  apply ac_sub_eq_integral hY.1 ((hA.mul_continuousOn hY.1.continuousOn).smul ε⁻¹) _ ht hx
  rw [uIcc_of_le hab, ← ae_restrict_iff' measurableSet_Icc]
  exact hY.2


theorem eq_zero (hY : Evolves A ε a b Y) (hab : a ≤ b)
    (hA : IntervalIntegrable A volume a b) (ht : t ∈ uIcc a b) (hz : Y t = 0) :
    EqOn Y 0 (uIcc a b) := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hY.1.continuousOn
  have hK0 := (norm_nonneg _).trans (hK t ht)
  have hb : ∀ k : ℕ, ∀ u ∈ uIcc a b, ‖Y u‖ ≤ K * (1 / 2 : ℝ)^k * weight (speed A ε) t u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [pow_zero, mul_one]
      exact (hK u hu).trans (le_mul_of_one_le_right hK0 (one_le_weight ..))
    | succ k ih =>
      intro u hu
      have he := hY.integral hab hA ht hu
      rw [hz, sub_zero] at he
      rw [he, pow_succ, ← mul_assoc]
      exact contract hA ht hu (by positivity) ih
  intro u hu
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul K).mul_const (weight (speed A ε) t u)
  have h := ge_of_tendsto hlim (Eventually.of_forall fun k => hb k u hu)
  simpa using h

theorem unique (hY : Evolves A ε a b Y) (hZ : Evolves A ε a b Z)
    (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (he : Y t = Z t) : EqOn Y Z (uIcc a b) := by
  have h := (hY.sub hZ).eq_zero hab hA ht (sub_eq_zero.mpr he)
  exact fun x hx => sub_eq_zero.mp (h hx)

theorem mul_const (hY : Evolves A ε a b Y) (C : Mat n) :
    Evolves A ε a b (fun u => Y u * C) := by
  refine ⟨((ContinuousLinearMap.mul ℝ (Mat n)).flip C).lipschitzWith.comp_absolutelyContinuousOnInterval
    hY.1, ?_⟩
  filter_upwards [hY.2] with u hu
  simpa only [smul_mul_assoc, mul_assoc] using hu.mul_const C

end Evolves

theorem U_compose {z : ℝ} (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hz : z ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    U A ε x z * U A ε z t = U A ε x t := by
  apply ((evolves_U hab hA hz ε).mul_const (U A ε z t)).unique
    (evolves_U hab hA ht ε) hab hA hz _ hx
  simp only [U_self hA hz, one_mul]

theorem U_mul_reverse (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    U A ε x t * U A ε t x = 1 :=
  (U_compose hab hA hx ht hx ε).trans (U_self hA hx ε)

end Crossing

