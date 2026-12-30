module

public import Proofs.Variation
public import Proofs.Taylor

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Cluster
open Adapt Metric
variable {n m k : ℕ} {B X Y : Mat n} {S : Finset (Fin n)} {u : Fin n → ℂ} {z : ℂ}
  {M ρ L K δ η d : ℝ}

open Variation Real
variable {a b x : ℝ} {f g : ℝ → ℂ}

theorem primitive_estimate {C : ℝ} (hm : 0 < d)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z)
    (ht : (∫ z in a..b, speed m d f g z) ≤ d^(m-1)/2)
    (hc : ∀ z ∈ Icc a b, ‖f z‖^(1/(m:ℝ)) ≤ C) :
    ‖f b-f a‖ ≤ (d+C) * (d^(m-1)/2) := by
  have hC := (show 0 ≤ ‖f a‖^(1/(m:ℝ)) by positivity).trans (hc a (left_mem_Icc.mpr hab))
  have hi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg.integrableOn_Icc
  have hi' : IntervalIntegrable (speed m d f g) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (speed_cont _ hm hf hg).integrableOn_Icc
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hf' hi]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  apply (intervalIntegral.integral_mono_on hab hi.norm (hi'.const_mul (d+C)) ?_).trans
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  intro z hz
  rw [speed,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (hc z hz) _) (norm_nonneg _)

theorem root_estimate {y : ℝ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hd : 0 < d) (he : d ≤ δ) (hy : 0 ≤ y)
    (h : y^m ≤ (d+y) * (d^(m-1)/2) + K*δ^m) : y ≤ (2*K+1)*δ := by
  have hδ := hd.trans_le he
  rcases le_total y δ with h'|h'
  · exact h'.trans (le_mul_of_one_le_left hδ.le (by linarith))
  have h1 : y*δ^(m-1) ≤ y^m := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h' (m-1)) hy).trans_eq
    rw [← pow_succ',Nat.sub_add_cancel hm]
  have h2 := mul_le_mul (add_le_add_left he y)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.le he (m-1)) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)
  rw [show δ^m = δ*δ^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm]] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hδ (m-1))).mp
  linarith

theorem increment (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hd : 0 < d) (he : d ≤ δ)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z)
    (ht : (∫ z in a..b, speed m d f g z) ≤ d^(m-1)/2)
    (ha : ‖f a‖ ≤ K*δ^m) :
    ‖f b-f a‖ ≤ (K+1)*d^(m-1)*δ := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.norm
  let y := ‖f u‖^(1/(m:ℝ))
  have hmax' : ∀ z ∈ Icc a b, ‖f z‖^(1/(m:ℝ)) ≤ y :=
    fun z hz => rpow_le_rpow (norm_nonneg _) (hmax hz) (by positivity)
  have hi : IntervalIntegrable (speed m d f g) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (speed_cont _ hd hf hg).integrableOn_Icc
  have ht' := (intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
    (Eventually.of_forall (speed_nonneg m hd f g)) hi).trans ht
  have hu' : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
  have hb := primitive_estimate hd hu.1 (hf.mono hu') (hg.mono hu')
    (fun z hz => hf' _ ⟨hz.1,hz.2.trans_le hu.2⟩) ht' (fun z hz => hmax' z (hu' hz))
  have hy : y^m = ‖f u‖ := by
    rw [show y = ‖f u‖^(1/(m:ℝ)) from rfl,one_div,rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
  have hb' := (norm_le_norm_sub_add (f u) (f a)).trans (add_le_add hb ha)
  rw [← hy] at hb'
  have h := root_estimate hm hK hd he (by unfold y; positivity) hb'
  apply (primitive_estimate hd hab hf hg hf' ht hmax').trans
  apply (mul_le_mul_of_nonneg_right (add_le_add he h)
    (by positivity : 0 ≤ d^(m-1)/2)).trans_eq
  ring

end Cluster
end Crossing
