module

public import Proofs.Primitive

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Volterra

variable {n : ℕ} {a b t x : ℝ} {A Y : Path n} {ε : ℝ}

def speed (A : Path n) (ε u : ℝ) := ‖ε⁻¹‖ * ‖A u‖

theorem speed_int (hA : IntervalIntegrable A volume a b) (ε : ℝ) :
    IntervalIntegrable (speed A ε) volume a b := hA.norm.const_mul _

theorem contract (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b)
    {K : ℝ} (hK : 0 ≤ K)
    (hY : ∀ u ∈ uIcc a b, ‖Y u‖ ≤ K * weight (speed A ε) t u) :
    ‖ε⁻¹ • (∫ u in t..x, A u * Y u)‖ ≤ K * (1 / 2) * weight (speed A ε) t x := by
  let w := speed A ε
  have hw := speed_int hA ε
  have hi := (hw.mul_continuousOn (weight_cont hw ht)).const_mul K
  rw [← intervalIntegral.integral_smul]
  refine le_trans (intervalIntegral.norm_integral_le_abs_of_norm_le ?_
    (hi.mono_set (uIcc_subset_uIcc ht hx))) ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    have hu' := uIcc_subset_uIcc ht hx (uIoc_subset_uIcc hu)
    rw [norm_smul]
    calc
      _ ≤ ‖ε⁻¹‖ * (‖A u‖ * (K * weight w t u)) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hY u hu') (norm_nonneg _))) (norm_nonneg _)
      _ = K * (speed A ε u * weight (speed A ε) t u) := by unfold w speed; ring
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_integral hw ht hx) hK

theorem term_cont (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (k : ℕ) :
    ContinuousOn (term A ε t k) (uIcc a b) := by
  induction k with
  | zero => rw [term]; exact continuousOn_const
  | succ k ih =>
    rw [term]
    exact (primitive_ac (hA.mul_continuousOn ih) ht).continuousOn.const_smul ε⁻¹

theorem term_le (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) (k : ℕ) :
    ∀ x ∈ uIcc a b, ‖term A ε t k x‖ ≤
      ‖(1 : Mat n)‖ * (1 / 2 : ℝ) ^ k * weight (speed A ε) t x := by
  induction k with
  | zero =>
    intro x hx
    rw [term, pow_zero, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_weight ..)
  | succ k ih =>
    intro x hx
    rw [term, pow_succ, ← mul_assoc]
    exact contract hA ht hx (by positivity) ih

theorem majorant (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ k, ∀ x ∈ uIcc a b, ‖term A ε t k x‖ ≤ g k := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (weight_cont (speed_int hA ε) ht)
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨_, (hs.mul_left ‖(1 : Mat n)‖).mul_right C, ?_⟩
  intro k x hx
  exact le_trans (term_le hA ht ε k x hx) (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hC x hx)) (by positivity))


theorem norm_summable (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    Summable (fun k => ‖term A ε t k x‖) := by
  obtain ⟨g, hg, hb⟩ := majorant hA ht ε
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb k x hx) hg

theorem continuous_U (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) :
    ContinuousOn (fun x => U A ε x t) (uIcc a b) := by
  obtain ⟨g, hg, hb⟩ := majorant hA ht ε
  exact continuousOn_tsum (term_cont hA ht ε) hg hb

theorem U_integral (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    U A ε x t = 1 + ε⁻¹ • (∫ u in t..x, A u * U A ε u t) := by
  obtain ⟨g, hg, hb⟩ := majorant hA ht ε
  have sub := uIcc_subset_uIcc ht hx
  have hi : HasSum (fun k => ∫ u in t..x, A u * term A ε t k u)
      (∫ u in t..x, A u * U A ε u t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun k u => A u * term A ε t k u) (f := fun u => A u * U A ε u t)
      (fun k u => g k * ‖A u‖) ?_ ?_ ?_ ?_ ?_
    · intro k
      exact ((hA.mul_continuousOn (term_cont hA ht ε k)).mono_set sub).def'.aestronglyMeasurable
    · intro k
      filter_upwards with u hu
      rw [mul_comm (g k)]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (hb k u (sub (uIoc_subset_uIcc hu))) (norm_nonneg _))
    · filter_upwards with u _
      exact hg.mul_right _
    · simp only [tsum_mul_right]
      exact ((hA.mono_set sub).norm.const_mul _)
    · filter_upwards with u hu
      exact (norm_summable hA ht (sub (uIoc_subset_uIcc hu)) ε).of_norm.hasSum.mul_left _
  unfold U
  rw [(norm_summable hA ht hx ε).of_norm.tsum_eq_zero_add, term]
  exact congrArg ((1 : Mat n) + ·) (hi.const_smul ε⁻¹).tsum_eq

theorem U_self (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) : U A ε t t = 1 := by
  simp [U_integral hA ht ht ε]

end Volterra
end Crossing

