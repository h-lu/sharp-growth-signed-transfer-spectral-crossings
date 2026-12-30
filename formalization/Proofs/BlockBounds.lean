module

public import Proofs.DualRoots
public import Proofs.Upper

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace BlockFlows
open Real
variable {d n m j : ℕ} {M L ρ C K a b ε x t : ℝ} {A E : Path d}

theorem order_scale (hm : 1 ≤ j) (h : j ≤ m) (he : positiveTime ε) :
    scale j 1 ε ≤ scale m 1 ε := by
  rcases hm.eq_or_lt with h1|h1
  · subst j
    simpa [scale_of_simple] using eps_le_scale h zero_lt_one he.1 he.2.le
  have hv : 0 < (j:ℝ) := by positivity
  apply rpow_le_rpow_of_exponent_ge he.1 he.2.le
  rw [theta,theta,ite_eq_right h1.ne',ite_eq_right (h1.trans_le h).ne']
  have hm' : (j:ℝ) ≤ m := by exact_mod_cast h
  exact min_le_min (one_div_le_one_div_of_le (by positivity) (by linarith))
    (one_div_le_one_div_of_le hv hm')

theorem cap_min (ha : admissible m 1 M L ρ a b A) : admissible (min m d) 1 M L ρ a b A :=
  ⟨ha.1,ha.2.1,ha.2.2.1,fun x hx z =>
    le_min (ha.2.2.2 x hx z) (diskCap.full (A x) ρ z)⟩

theorem pert_cost (hm : 1 ≤ m) (he : positiveTime ε) (hC : 0 < C) (hK : 0 ≤ K) (_hL : 0 ≤ L)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) (hl : b-a ≤ L)
    (hE : ∀ u ∈ Icc a b, ‖E u‖ ≤ K*ε) :
    C / scale m 1 ε ^ (m-1) * (∫ u in t..x, ‖E u‖) ≤
      C * K * L * scale m 1 ε := by
  have hd := scale_pos m 1 he.1
  have hep := he.1
  have hc : ε ≤ (scale m 1 ε)^m := by
    rcases hm.eq_or_lt with hm|hm
    · subst m;simp [scale_of_simple]
    exact eps_le_scale_pow hm he.1 he.2.le 1
  have hbound : ∀ u ∈ uIoc t x, ‖‖E u‖‖ ≤ K*ε := by
    rw [uIoc_of_le hx.1]
    intro u hu
    simpa using hE u ⟨ht.1.trans hu.1.le,hu.2.trans hx.2⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
  have hi' := (le_abs_self _).trans hi
  have hl' : x-t ≤ L := (sub_le_sub hx.2 ht.1).trans hl
  have hq : K*ε * (x-t) ≤ K * (scale m 1 ε)^m * L :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc hK) hl' (sub_nonneg.mpr hx.1) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (hi'.trans hq) (by positivity))
  rw [show (scale m 1 ε)^m = scale m 1 ε ^ (m-1) * scale m 1 ε by
    rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp
  exact le_rfl

def estimate (d m : ℕ) (M L ρ K C ε : ℝ) : Prop :=
  ∀ a b : ℝ, ∀ A E : Path d, admissible m 1 M L ρ a b A →
    ContinuousOn E (Icc a b) → (∀ t ∈ Icc a b, ‖E t‖ ≤ K*ε) →
    intervalPairs a b fun x t =>
      ‖U (A+E) ε x t‖ ≤ exp ((S A 1 x t + C*scale m 1 ε)/ε)

theorem fixed_estimate (hd : 0 < d) (hm : 0 < m) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hr : 0 < ρ) (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), nearZero fun ε => estimate d m M L ρ K C ε := by
  have hm' : 1 ≤ min m d := le_min hm hd
  obtain ⟨C,hC,hc⟩ := growthUpper d (min m d) 1 M L ρ
    ⟨hm',min_le_right _ _,zero_lt_one,by norm_num,hM,hL,hr⟩
  refine ⟨C+C*K*L,by positivity,?_⟩
  unfold nearZero at *
  filter_upwards [hc,near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε hc he he'
  have ht' : positiveTime ε := ⟨he,he'⟩
  intro a b A E ha hE hb t ht x hx
  have hI : IntegrableOn E (Icc a b) := hE.integrableOn_Icc
  have hu := ((hc a b A (cap_min ha)).2.2.1 E hI).2 1 ⟨le_rfl,hd⟩ t ht x hx
  have hv := Propagation.vol_positive ha.1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (ha.2.2.1.continuous.add hE).integrableOn_Icc) (show 1 ≤ d from hd) ht hx ε
  rw [vol_first] at hv
  rw [← log_le_iff_le_exp hv,le_div_iff₀ he,mul_comm]
  simp only [growth,vol_first] at hu
  have hr' := mul_le_mul_of_nonneg_left (order_scale hm' (min_le_left _ _) ht')
    (show 0 ≤ C+C*K*L by positivity)
  linarith only [hu,hr',pert_cost hm' ht' hC hK hL ht hx ha.2.1 hb]

def uniform (n : ℕ) (M L ρ K C ε : ℝ) : Prop :=
  ∀ d ∈ Icc 1 n, ∀ m ∈ Icc 1 n, estimate d m M L ρ K C ε

theorem uniform_estimate (n : ℕ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hr : 0 < ρ) (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), nearZero fun ε => uniform n M L ρ K C ε := by
  let ι := ↥(Icc 1 n) × ↥(Icc 1 n)
  have h (v : ι) : ∃ C > (0:ℝ), nearZero fun ε =>
      estimate v.1.val v.2.val M L ρ K C ε :=
    fixed_estimate v.1.property.1 v.2.property.1 hM hL hr hK
  choose C hC hc using h
  obtain ⟨R,hr'⟩ := Finite.bddAbove_range C
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  unfold nearZero
  filter_upwards [near_pos,eventually_all.mpr hc] with ε he hε
  intro d hd m hm a b A E ha hE hb t ht x hx
  let v : ι := (⟨d,hd⟩,⟨m,hm⟩)
  refine (hε v a b A E ha hE hb t ht x hx).trans (exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((hr' ⟨v,rfl⟩).trans (le_max_left _ _)) (scale_pos _ _ he).le)) he.le

end BlockFlows
end Crossing
