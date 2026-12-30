module

public import Proofs.ClassicalFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Perron
open Examples Matrix
variable {r : ℕ} {a x d ε γ : ℝ} {u : ℝ → ℝ}

def stretch (r : ℕ) (d : ℝ) : Mat r := diagonal fun i => (d:ℂ)^i.val

theorem stretch_loop (r : ℕ) (d y : ℝ) :
    loop r (d^r*y) * stretch r d = d • (stretch r d * loop r y) := by
  ext i j : 1
  simp only [stretch,mul_diagonal,diagonal_mul,Matrix.smul_apply,loop_formula,Complex.real_smul]
  by_cases hj : j = shift i 1
  · subst j
    by_cases hi : i.val+1 = r
    · simp [shift,hi, ← mul_assoc,← pow_succ']
    · simp [shift,hi,Nat.mod_eq_of_lt (show i.val+1 < r by omega),pow_succ']
  · simp [hj]

theorem stretch_act (d : ℝ) (v : Vec r) (i : Fin r) :
    act (stretch r d) v i = (d:ℂ)^i.val * v i := mulVec_diagonal (fun j : Fin r => (d:ℂ)^j.val) v.ofLp i

theorem stretch_bound (hd : d ∈ Icc (0:ℝ) 1) (v : Vec r) :
    ‖act (stretch r d) v‖ ≤ ‖v‖ := by
  apply norm_vec_mono
  intro i
  rw [stretch_act,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.1 hd.2)

theorem stretch_first (r : ℕ) (d : ℝ) : act (stretch r d) (coord r 0) = coord r 0 := by
  ext i : 1
  rw [stretch_act]
  simp [coord]
  split <;> simp_all

def slow (r : ℕ) (u : ℝ → ℝ) (a d ε : ℝ) : Path r :=
  fun x => loop r (d^r * u (d/ε*(x-a)))

theorem slow_cont (r : ℕ) (hc : Continuous u) (a d ε : ℝ) : Continuous (slow r u a d ε) :=
  gen_cont _ (u := fun x => d^r * u (d/ε*(x-a))) (by fun_prop)

theorem slow_flow (r : ℕ) (hc : Continuous u) (a d ε x : ℝ) :
    U (slow r u a d ε) ε x a * stretch r d =
      stretch r d * U (gen r u) 1 (d/ε*(x-a)) 0 := by
  let τ := fun t => d/ε*(t-a)
  let F := fun t => U (gen r u) 1 (τ t) 0
  let Y := fun t => stretch r d * F t
  have hd : ∀ t, HasDerivAt Y (ε⁻¹ • (slow r u a d ε t * Y t)) t := by
    intro t
    have hτ : HasDerivAt τ (d/ε) t := by
      simpa using (((hasDerivAt_id' t).sub_const a).const_mul (d/ε))
    have hf : HasDerivAt F ((d/ε) • (gen r u (τ t) * F t)) t := by
      simpa [F,Function.comp_def] using (deriv_U_every (gen_cont r hc) 1 (τ t) 0).scomp t hτ
    unfold Y
    rw [← mul_assoc,slow,stretch_loop,smul_mul_assoc,smul_smul,mul_assoc,
      mul_comm ε⁻¹,← div_eq_mul_inv,← mul_smul_comm]
    exact hf.const_mul _
  simpa [Y,F,τ,U_aa] using U_classical (slow_cont r hc a d ε) hd x a

theorem slow_act (r : ℕ) (hc : Continuous u) (a d ε x : ℝ) :
    act (U (slow r u a d ε) ε x a) (coord r 0) =
      act (stretch r d) (act (U (gen r u) 1 (d/ε*(x-a)) 0) (coord r 0)) := by
  rw [← act_mul,← slow_flow r hc,act_mul,stretch_first]

theorem slow_frozen [NeZero r] (hu : ∀ t, 0 ≤ u t)
    (hd : 0 < d) (he : 0 < ε) (a x : ℝ) :
    S (slow r u a d ε) 1 x a = ε * ∫ t in (0:ℝ)..(d/ε*(x-a)), u t ^ (1/(r:ℝ)) := by
  let f := fun t => u t ^ (1/(r:ℝ))
  have hx (t) : sigma 1 (slow r u a d ε t) = d * f (d/ε*(t-a)) := by
    rw [sigma_one,slow,loop_top hd.le (hu _)]
  unfold S
  simp_rw [hx]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
    (fun t => f (d/ε*t)) a,sub_self,intervalIntegral.integral_comp_mul_left f
      (div_pos hd he).ne',mul_zero,smul_eq_mul,← mul_assoc]
  rw [show d * (d/ε)⁻¹ = ε by field_simp]


variable [NeZero r]

theorem estimates.stretch (h : estimates r u γ) (hc : Continuous u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (a x d ε : ℝ), a ≤ x → d ∈ Ioc (0:ℝ) 1 → 0 < ε →
      let w := act (U (slow r u a d ε) ε x a) (coord r 0)
      c * Real.exp (γ*d*(x-a)/ε) ≤ ‖w 0‖ ∧ ‖w‖ ≤ C * Real.exp (γ*d*(x-a)/ε) := by
  obtain ⟨c,C,hc',hC,hb⟩ := h
  refine ⟨c,C,hc',hC,?_⟩
  intro a x d ε hx hd he
  have hh := hb (d/ε*(x-a)) (mul_nonneg (div_pos hd.1 he).le (sub_nonneg.mpr hx))
  dsimp only
  rw [slow_act r hc,show γ*d*(x-a)/ε = γ*(d/ε*(x-a)) by ring]
  refine ⟨?_,(stretch_bound (Ioc_subset_Icc_self hd) _).trans hh.2⟩
  simpa only [stretch_act,Fin.val_zero,pow_zero,one_mul] using hh.1

theorem frozen_estimate (r : ℕ) [NeZero r] (hc : Continuous u) (hu : ∀ t, 0 ≤ u t)
    (hp : Function.Periodic u 1) :
    ∃ C > (0:ℝ), ∀ (a x d ε : ℝ), a ≤ x → 0 < d → 0 < ε →
      |S (slow r u a d ε) 1 x a - pulseAverage r u*d*(x-a)| ≤ C*ε := by
  let f := fun t => u t ^ (1/(r:ℝ))
  have hf : Continuous f := hc.rpow_const fun _ => Or.inr (by positivity)
  have hper : Function.Periodic f 1 := fun t => by simp [f,hp t]
  obtain ⟨M,hM,hm⟩ := periodic_integral_cost hf hper
  refine ⟨M,hM,?_⟩
  intro a x d ε hx hd he
  have hh := hm (d/ε*(x-a)) (mul_nonneg (div_pos hd he).le (sub_nonneg.mpr hx))
  rw [slow_frozen hu hd he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh he.le)
  rw [← abs_of_pos he,← abs_mul]
  congr 1
  rw [abs_of_pos he]
  unfold f pulseAverage
  field_simp

end Perron

theorem scaled_log {c C y z ε : ℝ} (hc : 0 < c) (hC : 0 < C) (he : 0 < ε)
    (hl : c*Real.exp (z/ε) ≤ y) (hu : y ≤ C*Real.exp (z/ε)) :
    |ε * Real.log y - z| ≤ (|Real.log c| + |Real.log C| + 1)*ε := by
  have hy := lt_of_lt_of_le (show 0 < c*Real.exp (z/ε) by positivity) hl
  have hh := Real.log_le_log (by positivity) hl
  have hh' := Real.log_le_log hy hu
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hh'
  have ha := mul_le_mul_of_nonneg_right hh he.le
  have hb := mul_le_mul_of_nonneg_right hh' he.le
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at ha hb
  rw [abs_le]
  constructor
  · nlinarith [neg_le_abs (Real.log c),abs_nonneg (Real.log C)]
  · nlinarith [le_abs_self (Real.log C),abs_nonneg (Real.log c)]

end Crossing
