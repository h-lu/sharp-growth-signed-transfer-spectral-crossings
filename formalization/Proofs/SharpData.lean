module

public import Proofs.Jordan
public import Proofs.SmoothBounds
public import Proofs.Power
public import Proofs.Saturation
public import Proofs.PeriodicBump

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Sharp
open Examples Perron Real
variable {m j : ℕ} {s K γ α ε a b x y C M d : ℝ} {u : ℝ → ℝ} {F : Path m}

theorem eps_div_scale (hm : 2 ≤ m) (hs : 0 < s) :
    Tendsto (fun ε => ε / scale m s ε) (𝓝[>] 0) (𝓝 0) := by
  refine (pos_power_tends (sub_pos.mpr (theta_lt hm hs))).congr' ?_
  filter_upwards [near_pos] with ε he
  simp [scale,rpow_sub he]

theorem unsat_balance (hm : 2 ≤ m) (hs : 0 < s) (hu : ¬saturated m s) (he : 0 < ε) :
    (ε/scale m s ε)^s = (scale m s ε)^m := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hh := (lt_div_iff₀ (show 0 < (m:ℝ)-1 by linarith)).mp (lt_of_not_ge hu)
  have ht : theta m s = s/((m:ℝ)+s) := by
    rw [theta,ite_eq_right (show m ≠ 1 by omega)]
    apply min_eq_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hd := scale_pos m s he
  rw [div_rpow he.le hd.le,div_eq_iff (rpow_pos_of_pos hd _).ne',← rpow_natCast,
    ← rpow_add hd,scale,← rpow_mul he.le,ht,div_mul_cancel₀ _ (by positivity)]

theorem slow_regular (hm : 2 ≤ m) (hs : s ∈ Ioc (0:ℝ) 2)
    (h : pulse m u) (hu : ¬saturated m s) :
    ∃ M > (0:ℝ), nearZero fun ε =>
      regular s M (-1) (3/2) (slow m u (-1) (scale m s ε) ε) := by
  let G : Path m := fun x => u x • closing m
  have hp : Function.Periodic G 1 := fun t => congrArg (· • closing m) (h.2.1 t)
  have hv : ContDiff ℝ 2 G := by
    have hk : ContDiff ℝ 2 u := by simpa using h.1 2
    exact hk.smul contDiff_const
  obtain ⟨M,hM,hm'⟩ := Smooth.periodic_regular zero_lt_one hp hv hs
  obtain ⟨L,hL,hl⟩ := Smooth.fixed_regular (F := fun _ => jordan m) contDiff_const
    (show (-1:ℝ) < 3/2 by norm_num) hs
  refine ⟨L+M,by positivity,?_⟩
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  have hd := scale_pos m s he
  have hh : ε/scale m s ε ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos he hd,(div_le_one hd).mpr (eps_le_scale (by omega) hs.1 he he'.le)⟩
  have heq : slow m u (-1) (scale m s ε) ε = (fun _ => jordan m) +
      Smooth.rescale (ε/scale m s ε) s (-1) G := by
    funext x
    simp only [Pi.add_apply,slow,loop,Smooth.rescale,G,smul_smul,
      unsat_balance hm hs.1 hu he,div_div_eq_mul_div,mul_div_assoc,div_mul_eq_mul_div,mul_comm]
  rw [heq]
  exact hl.add (hm' _ hh _ _ _ (by norm_num)) (by norm_num)

theorem pulse_gap (hm : 2 ≤ m) (h : pulse m u) :
    0 ≤ pulseAverage m u ∧ ((m:ℝ)-1)^2*pulseAverage m u < pulseRate m u := by
  let _ : NeZero m := ⟨by omega⟩
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ =>
    Real.rpow_nonneg (h.2.2.1 t) _,?_⟩
  apply h.2.2.2.2.2.trans_le
  apply le_trans _ (pulse_estimates h).1
  have hf : 1 ≤ (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  apply log_le_log (by have := Nat.factorial_pos m; positivity)
  have hs := one_div_le_one_div_of_le zero_lt_one hf
  linarith

/-- Conditions on the traceless part before the linear scalar drift is chosen. -/
def base (m : ℕ) (s γ α : ℝ) (G : ℝ → Path m) : Prop :=
  ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ nearZero fun ε =>
    let A := G ε
    let d := scale m s ε
    Continuous A ∧ regular s M (-1) (3/2) A ∧ (∀ t, realMat (A t)) ∧
      (∀ t, (A t).trace = 0) ∧ irreducible A (-1) (3/2) ∧
      (∀ x ∈ Icc (-1:ℝ) (3/2), |level A ε (-1) (coord m 0) x - γ*d*(x+1)| ≤ C*ε ∧
        |S A 1 x (-1) - α*d*(x+1)| ≤ C*ε)


theorem pulse_bounds [NeZero m] (h : pulse m u) :
    ∃ C > (0:ℝ), ∀ (a x d ε : ℝ), a ≤ x → d ∈ Ioc (0:ℝ) 1 → 0 < ε →
      |level (slow m u a d ε) ε a (coord m 0) x - pulseRate m u*d*(x-a)| ≤ C*ε ∧
      |S (slow m u a d ε) 1 x a - pulseAverage m u*d*(x-a)| ≤ C*ε := by
  have hc := (h.1 0).continuous
  obtain ⟨c,L,hc',hL,hl⟩ := (pulse_estimates h).2.stretch hc
  obtain ⟨B,hB,hb⟩ := frozen_estimate m hc h.2.2.1 h.2.1
  let M := |log c| + |log L| + 1
  refine ⟨max M B,by positivity,?_⟩
  intro a x d ε hx hd he
  have ht := hl a x d ε hx hd he
  exact ⟨(scaled_log hc' hL he (ht.1.trans (PiLp.norm_apply_le _ _)) ht.2).trans
    (mul_le_mul_of_nonneg_right (le_max_left M _) he.le),
    (hb a x d ε hx hd.1 he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)⟩

def pulses (m : ℕ) (s : ℝ) (u : ℝ → ℝ) (ε : ℝ) := slow m u (-1) (scale m s ε) ε

theorem pulse_eq (m : ℕ) (s K : ℝ) (u : ℝ → ℝ) (ε : ℝ) :
    pulsePath m s K u ε = drift (pulses m s u ε) K := by
  funext t
  simp only [pulsePath,pulses,drift,slow,loop,add_assoc,sub_neg_eq_add,
    div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm]

theorem pulse_base (hm : 2 ≤ m) (hs : s ∈ Ioc (0:ℝ) 2) (h : pulse m u) (hu : ¬saturated m s) :
    base m s (pulseRate m u) (pulseAverage m u) (pulses m s u) := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨M,hM,hreg⟩ := slow_regular hm hs h hu
  obtain ⟨C,hC,hcost⟩ := pulse_bounds h
  refine ⟨M,C,hM,hC,?_⟩
  unfold nearZero
  filter_upwards [near_pos,hreg,eps_tends.eventually_lt_const zero_lt_one,
    (scale_tends (show 1 ≤ m by omega) hs.1).eventually_lt_const zero_lt_one] with ε he hr he' hd'
  have hd := scale_pos m s he
  exact ⟨slow_cont _ (h.1 0).continuous _ _ _,hr,fun t => loop_real _ _,
    fun t => loop_trace hm _,slow_irred hm h he (eps_le_scale (show 1 ≤ m by omega) hs.1 he he'.le),
    fun x hx => by simpa only [pulses,sub_neg_eq_add] using hcost (-1) x _ ε hx.1 ⟨hd,hd'.le⟩ he⟩

theorem twist_base (hm : 2 ≤ m) (hs : s ∈ Ioc (0:ℝ) 2) (hu : saturated m s) :
    base m s 1 0 (fun _ => twist m) := by
  let _ : NeZero m := ⟨by omega⟩
  have hc : ContDiff ℝ 2 (twist m) := by simpa using twist_smooth m 2
  obtain ⟨M,hM,hreg⟩ := Smooth.fixed_regular hc (show (-1:ℝ) < 3/2 by norm_num) hs
  obtain ⟨c,L,hc',hL,hl⟩ := (unit_estimates m).stretch continuous_const
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => Q m (t+1)) (Icc (-1:ℝ) (3/2)) by unfold Q;fun_prop)
  let D := max 1 B * L
  have hD : 0 < D := by unfold D;positivity
  refine ⟨M, |log c| + |log D| + 1,hM,by positivity,?_⟩
  unfold nearZero
  filter_upwards [near_pos,(scale_tends (show 1 ≤ m by omega) hs.1).eventually_lt_const zero_lt_one] with ε he hd'
  have hd := scale_pos m s he
  refine ⟨hc.continuous,hreg,twist_real _,twist_trace hm,twist_irred hm,?_⟩
  intro x hx
  constructor
  · have ht := hl (-1) x _ ε hx.1 ⟨hd,hd'.le⟩ he
    simp only [sub_neg_eq_add] at ht
    unfold level radius
    rw [twist_flow hm (Exceptional.power hm hu he) he,act_mul]
    apply scaled_log hc' hD he
    · apply le_trans _ (PiLp.norm_apply_le _ (0 : Fin m))
      rw [Q_first hm]
      exact ht.1
    · refine (norm_act_le _ _).trans ?_
      dsimp [D]
      rw [mul_assoc]
      exact mul_le_mul ((hB x hx).trans (le_max_right _ _)) ht.2 (norm_nonneg _) (by positivity)
  · simp [S,sigma_one,twist_top hm]
    positivity

end Sharp
end Crossing
