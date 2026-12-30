module

public import Proofs.Saturation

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

variable (W : Bounds n m M ρ) (Q : Tests n m M ρ)
def price := Moving.cost W Q 1
def transition := Moving.jump n (max 1 Q.C)
def expense := 2*price W Q + transition Q
def boundary (j : ℕ) (ε d : ℝ) :=
  ε*log ((price W Q)^(2*n)/d^(j*(m-1))) + ε*transition Q

theorem price_one : 1 ≤ price W Q := (Moving.cost_spec W Q 1).1
theorem transition_nonneg : 0 ≤ transition Q :=
  Moving.jump_nonneg n (zero_lt_one.trans_le (le_max_left _ _))
theorem expense_pos : 0 < expense W Q := by
  unfold expense
  linarith [price_one W Q,transition_nonneg Q]

theorem local_growth [NeZero n] (hm : 1 < m) (hs : 1 < s)
    (ha : admissible m s M L ρ a b A) (hp : P.onInterval a b) (hf : Fits W Q A P d)
    (he : 0 < ε) (hd : 0 < d) (hed : ε ≤ d^m) (hr : 2 ≤ 1/d)
    (hj : j ∈ Icc 1 n) (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    growth A ε j x t ≤ S A j x t + price W Q*(2*d)*(x-t) +
      ε*log ((price W Q)^(2*n)/d^(j*(m-1))) + ε*(P.cells*transition Q) := by
  obtain ⟨hK,-,-,h2,h3,h4,h5⟩ := Moving.cost_spec W Q 1
  have hR : (2:ℝ) ∈ Icc 2 (1/d) := ⟨le_rfl,hr⟩
  have hη := (Fixed.scale_facts hd hR).1
  let F := fun y => Classical.choice (frame_exists (A y) hη.1)
  let V : Path n := fun y => (F y).S (A y)
  let K := price W Q
  have hV : ∀ y ∈ Icc a b, (V y).det ≠ 0 ∧ ‖(V y)⁻¹‖ ≤ K ∧ ‖V y‖ ≤ K/d^(m-1) :=
    fun y hy => ⟨(F y).det_ne,((F y).inverse_le hη.1).trans h2,
      (Fixed.norm_estimate W (ha.good y hy) hd hR (F y)).trans
        (div_le_div_of_nonneg_right h3 (by positivity))⟩
  have hi := int_of_Icc ha.1 ha.int
  have ht' := mem_uIcc_of_le ht.1 ht.2
  have hY : Evolves (drive P A 0 1) ε a b (fun y => U A ε y t) := by
    simpa [drive,interp] using evolves_U ha.1 hi ht' ε
  have hE : IntervalIntegrable (0:Path n) volume a b := intervalIntegrable_const
  have hA := ha.2.2.1.continuous
  have h := chain_volume (m := m) (Y := fun y => U A ε y t) hp
    (rate_int hA ha.1 hE m j ε d (2*d) K) hj.2 (transition_nonneg Q) hK hd ht hx
    (Volterra.U_self hi ht' ε) hV (fun _ hi' _ hu _ hv =>
      Moving.cell W Q hm hs ha hp hf he hd hed hR (by norm_num : ‖(1:ℂ)‖ ≤ 2)
        h4 h5 hE hj hY F hi' hu hv)
  have hv := log_le_log (vol_positive ha.1 hi hj.2 ht hx ε) h
  have hk : 0 < K := zero_lt_one.trans_le hK
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,
    integral_rate (hA.mono (Icc_subset_Icc ht.1 hx.2)) hx.1
      (interval_sub hE ht ⟨ht.1.trans hx.1,hx.2⟩)] at hv
  simp only [Pi.zero_apply,norm_zero,intervalIntegral.integral_zero,mul_zero,add_zero] at hv
  apply (mul_le_mul_of_nonneg_left hv he.le).trans_eq
  change ε * (log (K^(2*n)/d^(j*(m-1))) + ((_ + K * _ * _) / ε + _)) = _ + K*_*_ + ε*log (K^_ / _) + _
  rw [mul_add,mul_add ε,mul_div_cancel₀ _ he.ne']
  ring


theorem local_cost [NeZero n] (hm : 1 < m) (hs : 1 < s)
    (ha : admissible m s M L ρ a b A) (hab : a < b) (hH : 1 ≤ H)
    (hH' : M ≤ W.radius*H) (he : 0 < ε) (hd : 0 < d) (hed : d^m = ε) (hr : 2 ≤ 1/d)
    (hi : IntervalIntegrable (mass Q.T H m A a b d) volume a b)
    (hj : j ∈ Icc 1 n) (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    growth A ε j x t ≤ S A j x t +
      expense W Q * d * (∫ z in a..b, mass Q.T H m A a b d z) + boundary W Q j ε d := by
  let w := mass Q.T H m A a b d
  let I := ∫ z in a..b, w z
  have hw : ∀ z ∈ Icc a b, 1 ≤ w z := fun _ _ => hH.trans (mass_min _ hd _ _ _ _ _ _)
  have hl : x-t ≤ I := (sub_le_sub hx.2 ht.1).trans
    (Mesh.length_le hi hw (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le)
  obtain ⟨P,hp,hl',hc⟩ := Mesh.by_integral hab.le (by positivity : 0 < d^(m-1)) hi hw
  have hf : Fits W Q A P d := ⟨hl'.fine hp hi hw,
    local_size W.radius_pos hH' hd hs ha.2.2.1 hi hp hl',
    local_test Q.smooth hH hm hab hd hs ha.2.2.1 hi hp hl'⟩
  have h1 := local_growth W Q hm hs ha hp hf he hd hed.ge hr hj ht hx
  have h2 : ε*P.cells ≤ d*I + ε := by
    apply (mul_le_mul_of_nonneg_left hc he.le).trans_eq
    rw [mul_add,mul_one]
    congr 1
    conv_lhs => lhs; rw [← hed,show d^m = d*d^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm.le]]
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have hk := zero_lt_one.trans_le (price_one W Q)
  have h3 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ price W Q*(2*d))
  have h4 := mul_le_mul_of_nonneg_right h2 (transition_nonneg Q)
  change _ ≤ _ + expense W Q * d * I + _
  unfold expense boundary
  linarith

theorem subinterval [NeZero n] (hm : 1 < m) (hs : 1 < s)
    (ha : admissible m s M L ρ a b A) (hu : a ≤ u) (hv : v ≤ b) (huv : u < v)
    (hH : 1 ≤ H) (hH' : M ≤ W.radius*H)
    (he : 0 < ε) (hd : 0 < d) (hed : d^m = ε) (hr : 2 ≤ 1/d)
    (hi : IntervalIntegrable (mass Q.T H m A a b d) volume a b)
    (hj : j ∈ Icc 1 n) (ht : t ∈ Icc u v) (hx : x ∈ Icc t v) :
    growth A ε j x t ≤ S A j x t +
      expense W Q * d * (∫ z in u..v, mass Q.T H m A a b d z) + boundary W Q j ε d := by
  have hsub := Icc_subset_Icc hu hv
  have heq : EqOn (mass Q.T H m A u v d) (mass Q.T H m A a b d) (uIcc u v) := by
    rw [uIcc_of_le huv.le]
    exact fun _ hz => mass_eq ha.2.2.1 hs huv hsub hz _ _ _ _
  have hi' := interval_sub hi (hsub (left_mem_Icc.mpr huv.le)) (hsub (right_mem_Icc.mpr huv.le))
  rw [← intervalIntegral.integral_congr heq]
  exact local_cost W Q hm hs (restrict_class ha hs hu hv huv) huv hH hH' he hd hed hr
    (hi'.congr (heq.symm.mono uIoc_subset_uIcc)) hj ht hx

end Exceptional
end Crossing
