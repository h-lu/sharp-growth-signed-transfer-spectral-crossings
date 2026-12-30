module

public import Proofs.Upper

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Exceptional
open Adapt Cluster Crossing.Partition Propagation Moving Real
variable {n m j i : ℕ} {s M L ρ ε d a b x y t u v δ C H K : ℝ}
  {A : Path n} {P : Mesh} {T : Finset (Mat n → ℂ)}

theorem consequences (hm : 1 < m) (hs : saturated m s) :
    1 < s ∧ 0 ≤ (m:ℝ)-1-m/s ∧ theta m s = 1/(m:ℝ) ∧
      1/(m:ℝ) < theta (m-1) s := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have h0 : 0 < (m:ℝ)-1 := by linarith
  have hp := (div_le_iff₀ h0).mp hs
  have h1 : 1 < s := lt_of_lt_of_le ((lt_div_iff₀ h0).mpr (by linarith)) hs
  have h2 := zero_lt_one.trans h1
  refine ⟨h1,sub_nonneg.mpr ((div_le_iff₀ h2).mpr (by linarith)),?_,?_⟩
  · rw [theta,ite_eq_right hm.ne']
    apply min_eq_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [theta]
  split
  next =>
    rw [min_eq_right h1.le]
    exact (div_lt_one (by positivity)).mpr hm'
  next =>
    rw [Nat.cast_sub hm.le,Nat.cast_one]
    apply lt_min
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    · exact one_div_lt_one_div_of_lt h0 (by linarith)

theorem scale_eq (hm : 1 < m) (hs : saturated m s) (ε : ℝ) :
    scale m s ε = ε^(1/(m:ℝ)) := by rw [scale,(consequences hm hs).2.2.1]

theorem power (hm : 1 < m) (hs : saturated m s) (he : 0 < ε) :
    (scale m s ε)^m = ε := by
  rw [scale_eq hm hs,one_div,rpow_inv_natCast_pow he.le (by omega)]

theorem factor_small (hm : 1 < m) (hs : saturated m s) (hd : d ∈ Ioc (0:ℝ) 1) :
    Variation.factor m s d ≤ 2 := by
  rw [Variation.factor]
  exact (add_le_add_right (rpow_le_one hd.1.le hd.2 (consequences hm hs).2.1) _).trans_eq
    (by norm_num)

theorem lower_scale (hm : 1 < m) (hs : saturated m s) (C : ℝ) (hδ : 0 < δ) :
    nearZero fun ε => C*scale (m-1) s ε ≤ δ*scale m s ε := by
  have h := consequences hm hs
  have h' : 0 < theta (m-1) s - theta m s := sub_pos.mpr (h.2.2.1.trans_lt h.2.2.2)
  have ht := (pos_power_tends h').const_mul C
  rw [mul_zero] at ht
  unfold nearZero
  filter_upwards [near_pos,ht.eventually_lt_const hδ] with ε he hε
  have hv := mul_le_mul_of_nonneg_right hε.le (scale_pos m s he).le
  simpa only [scale,mul_assoc,← rpow_add he,sub_add_cancel] using hv

theorem endpoint_decay (hm : 1 < m) (hs : saturated m s)
    (hC : 1 ≤ C) (H : ℝ) (hδ : 0 < δ) :
    nearZero fun ε => ε * log (C/scale m s ε^(j*(m-1))) + ε*H ≤ δ*scale m s ε := by
  have h1 := consequences hm hs
  have h2 := (theta_lt hm (zero_lt_one.trans h1.1))
  have h3 := sub_pos.mpr h2
  have h4 := (pos_power_tends h3).mul_const (log C + H)
  have h5 := (rpow_log_zero h3).const_mul (((j*(m-1):ℕ):ℝ)*theta m s)
  have h6 := h4.add h5
  simp only [zero_mul,mul_zero,add_zero] at h6
  have hc := zero_lt_one.trans_le hC
  unfold nearZero
  filter_upwards [near_pos,h6.eventually_lt_const hδ] with ε he hε
  have hh := mul_le_mul_of_nonneg_right hε.le (scale_pos m s he).le
  have hp : ε^(1-theta m s)*scale m s ε = ε := by
    rw [scale,← rpow_add he,sub_add_cancel,rpow_one]
  rw [add_mul,mul_right_comm (ε ^ _),hp,mul_assoc _ (ε^_ * _),mul_right_comm (ε^_),
      hp,one_div,log_inv] at hh
  rw [log_div hc.ne' (pow_ne_zero _ (scale_pos _ _ he).ne'),log_pow,scale,log_rpow he]
  unfold scale at hh
  linarith


theorem deriv_restrict (h : regular s M a b A) (hs : 1 < s) (huv : u < v)
    (hsub : Icc u v ⊆ Icc a b) (hx : x ∈ Icc u v) :
    derivWithin A (Icc u v) x = derivWithin A (Icc a b) x :=
  (((Partition.first h hs).1.differentiableOn (by simp) _ (hsub hx)).hasDerivWithinAt.mono
    hsub).derivWithin (uniqueDiffOn_Icc huv _ hx)

theorem restrict (h : regular s M a b A) (hs : 1 < s) (huv : u < v)
    (hsub : Icc u v ⊆ Icc a b) : regular s M u v A := by
  have hc := Partition.first h hs
  rw [regular,ite_eq_right hs.not_ge]
  refine ⟨hc.1.mono hsub,?_,?_⟩
  · intro l hl z hz
    have h' := hc.2.1 l hl z (hsub hz)
    interval_cases l
    · simpa only [iteratedDerivWithin_zero] using h'
    · simpa only [iteratedDerivWithin_one,deriv_restrict h hs huv hsub hz] using h'
  · intro z hz y hy
    simpa only [iteratedDerivWithin_one,deriv_restrict h hs huv hsub hz,
      deriv_restrict h hs huv hsub hy] using hc.2.2 z (hsub hz) y (hsub hy)

theorem restrict_class (h : admissible m s M L ρ a b A) (hs : 1 < s)
    (hu : a ≤ u) (hv : v ≤ b) (huv : u < v) : admissible m s M L ρ u v A :=
  ⟨huv.le,(sub_le_sub hv hu).trans h.2.1,restrict h.2.2.1 hs huv (Icc_subset_Icc hu hv),
    fun _ hz => h.2.2.2 _ (Icc_subset_Icc hu hv hz)⟩

theorem mass_eq (h : regular s M a b A) (hs : 1 < s) (huv : u < v)
    (hsub : Icc u v ⊆ Icc a b) (hx : x ∈ Icc u v)
    (T : Finset (Mat n → ℂ)) (H : ℝ) (m : ℕ) (d : ℝ) :
    mass T H m A u v d x = mass T H m A a b d x := by
  simp only [mass,termSpeed,Variation.speed,derivative,Function.comp_apply,tangent,
    Partition.velocity,deriv_restrict h hs huv hsub hx]

end Exceptional
end Crossing
