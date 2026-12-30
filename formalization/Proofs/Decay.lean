module

public import Proofs.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Truncate
open Real Propagation
variable {n m j N : ℕ} {s M L ρ K C D q r R ε d a b x t : ℝ}
  {A : Path n} {P : Mesh}

theorem shrink (hC : 0 < C) (he : 0 < ε) (hd : 0 < d) (hR : 2 ≤ R)
    (h : ε * log (C / d^(j*(m-1))) + C*R*d + q ≤ ε * N * log R) :
    C/d^(j*(m-1)) * exp (C*R*d/ε) / R^N / (R-1) ≤ exp (-q/ε) := by
  have hR' : 0 < R := by linarith
  apply (div_le_self (by positivity) (by linarith : 1 ≤ R-1)).trans
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
      log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,log_exp]
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_sub,mul_add,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne']
  linarith

theorem short_decay (hC : 0 < C) (he : 0 < ε) (hde : ε ≤ d)
    (hd : d ≤ 1) (hlog : m = 1 ∨ ε*log (1/ε) ≤ d) (hj : j ≤ n)
    (h : (finalCost n m C + K) / log 2 ≤ D) :
    C/d^(j*(m-1)) * exp (C*2*d/ε) / 2^⌈D*d/ε⌉₊ / (2-1) ≤ exp (-K*d/ε) := by
  have hd' := he.trans_le hde
  have hp := prefactor hC he hde hd hlog hj
  rw [neg_mul]
  apply shrink hC he hd' le_rfl
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp h) hd'.le
  have h2 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ he).mp (Nat.le_ceil (D*d/ε))) hl.le
  linarith

theorem long_decay (hC : 0 < C) (he : 0 < ε) (he' : ε < 1) (hde : ε ≤ scale m s ε)
    (hd : scale m s ε ≤ 1) (hr : 2 ≤ 1/scale m s ε)
    (hlog : m = 1 ∨ ε*log (1/ε) ≤ scale m s ε) (hj : j ≤ n)
    (hθ : 0 < theta m s) (h : (finalCost n m C + C + q) / theta m s ≤ D) :
    let d := scale m s ε
    C/d^(j*(m-1)) * exp (C*(1/d)*d/ε) / (1/d)^(longDegree D ε) / (1/d-1) ≤
      exp (-q/ε) := by
  let d := scale m s ε
  have hd' : 0 < d := he.trans_le hde
  have hp := prefactor hC he hde hd hlog hj
  have hl : 0 < log (1/ε) := log_pos ((one_lt_div he).mpr he')
  have h1 := (div_le_iff₀ hθ).mp h
  have h2 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (mul_pos he hl)).mp (Nat.le_ceil (D/(ε*log (1/ε))))) hθ.le
  have h4 := mul_le_of_le_one_right (hC.le.trans (finalCost_ge n m hC.le)) hd
  apply shrink hC he hd' hr
  have heq : log (1/d) = theta m s * log (1/ε) := by
    rw [one_div,log_inv,one_div,log_inv,show d = ε^theta m s from rfl,log_rpow he,mul_neg]
  rw [heq, mul_assoc C,one_div_mul_cancel hd'.ne',mul_one,longDegree]
  change ε*log (C/d^(j*(m-1))) + C*2*d ≤ finalCost n m C * d at hp
  linarith [mul_pos hC hd']


def reserve (n : ℕ) (M L : ℝ) := (n:ℝ) * M * L + compoundCost n * (M * L)

theorem reserve_nonneg (n : ℕ) (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 ≤ reserve n M L := by
  have := compoundCost_pos n
  unfold reserve
  positivity

theorem actions (hM : 0 ≤ M) (ha : admissible m s M L ρ a b A)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) (hj : j ≤ n) :
    S A j x t + compoundCost n * (∫ w in t..x, ‖A w‖) ≤ reserve n M L := by
  have h1 : |x-t| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (sub_le_sub hx.2 ht.1).trans ha.2.1
  have h2 : ∀ w ∈ uIoc t x, ‖A w‖ ≤ M := by
    rw [uIoc_of_le hx.1]
    exact fun w hw => (ha.good w ⟨ht.1.trans hw.1.le,hw.2.trans hx.2⟩).1
  have h3 : ∀ w ∈ uIoc t x, ‖sigma j (A w)‖ ≤ (n:ℝ)*M := by
    intro w hw
    exact (sigma_abs _ hj).trans (mul_le_mul (by exact_mod_cast hj) (h2 _ hw)
      (norm_nonneg _) (by positivity))
  have h4 : ∀ w ∈ uIoc t x, ‖‖A w‖‖ ≤ M := by simpa using h2
  apply add_le_add
  · exact (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const h3).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity)))
  · apply mul_le_mul_of_nonneg_left _ (compoundCost_pos _).le
    exact (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const h4).trans
      (mul_le_mul_of_nonneg_left h1 hM))

theorem relative (hM : 0 ≤ M) (ha : admissible m s M L ρ a b A)
    (he : 0 < ε) (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) (hj : j ≤ n)
    (h : tailError P A ε j N x t ≤ exp (-(K + reserve n M L)/ε)) (v : Exterior n j) :
    let y := act (wedge j (U A ε x t)) v
    ‖act (truncation P A ε j N x t) v - y‖ ≤ exp (-K/ε) * ‖y‖ := by
  let y := act (wedge j (U A ε x t)) v
  let B := compoundCost n * (∫ w in t..x, ‖A w‖)
  have ht' := mem_uIcc_of_le ht.1 ht.2
  have hx' := mem_uIcc_of_le (ht.1.trans hx.1) hx.2
  have hi : IntervalIntegrable A volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr ha.2.2.1.continuous.integrableOn_Icc
  have hv : ‖v‖ ≤ exp (B/ε) * ‖y‖ := by
    have hv' := norm_act_le (wedge j (U A ε t x)) y
    have hvol := volume_reverse_le hx.1
      (interval_sub hi ht ⟨ht.1.trans hx.1,hx.2⟩) he hj
    calc
      _ = ‖act (wedge j (U A ε t x)) y‖ := by
        unfold y
        rw [← act_mul,← wedge_mul,U_mul_reverse ha.1 hi hx' ht',wedge_one,act_one]
      _ ≤ _ := hv'.trans (mul_le_mul_of_nonneg_right hvol (norm_nonneg _))
  have hr : ‖wedge j (U A ε x t) - truncation P A ε j N x t‖ * exp (B/ε) ≤ exp (-K/ε) := by
    have hl := mul_le_mul_of_nonneg_right h (exp_pos ((S A j x t + B)/ε)).le
    rw [tailError,mul_comm (exp _),mul_assoc,← exp_add,← add_div,neg_add_cancel_left,← exp_add] at hl
    apply hl.trans
    rw [exp_le_exp,← add_div]
    apply div_le_div_of_nonneg_right _ he.le
    have hb : S A j x t + B ≤ reserve n M L := actions hM ha ht hx hj
    linarith
  dsimp only
  rw [norm_sub_rev]
  have hm := norm_act_le (wedge j (U A ε x t) - truncation P A ε j N x t) v
  rw [act,map_sub,LinearMap.sub_apply] at hm
  apply hm.trans
  apply (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

end Truncate
end Crossing
