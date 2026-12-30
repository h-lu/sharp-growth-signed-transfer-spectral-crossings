module

public import Proofs.MarginEstimates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}

theorem Terminal.ordering.weaken (h : T.ordering x r) (hl : 1 < s) (hu : s ≤ r) :
    T.ordering x s :=
  ⟨hl,fun i hi j hj l hl' u hu' v hv =>
    (h.2 i hi j hj l hl' u hu' v hv).imp_right (fun h' => hu.trans h')⟩

theorem margin_order {q : ℝ} (hq : 0 < q) (hk : 0 < K)
    (hs' : K * exp (-(σ/4)/ε) ≤ 1) (hm : q ≤ exp (-3*σ/(4*ε))) :
    exp (σ/(2*ε)) ≤ 1 / (K*q) := by
  rw [le_div_iff₀ (mul_pos hk hq),mul_left_comm]
  apply le_trans _ hs'
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_) hk.le
  rw [← exp_add];congr 1;ring

theorem weak_log {d q : ℝ} (he : positiveTime ε) (hed : ε ≤ d) (hk : 0 < K) (hd : 0 ≤ D)
    (hq : 0 ≤ q) (hm : q ≤ exp (D*d/ε)) :
    K * ε^2 + ε*log (1+K*q) ≤ (2*K + D)*d := by
  have he' := he.1
  have hd' := he'.trans_le hed
  have hz : 1 + K*q ≤ (1+K)*exp (D*d/ε) := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_exp (by positivity)) (mul_le_mul_of_nonneg_left hm hk.le)
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hz) he'.le) _).trans
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,mul_add,mul_div_cancel₀ _ he'.ne']
  have h₁ : ε^2 ≤ d := by rw [sq];exact (mul_le_of_le_one_right he'.le he.2.le).trans hed
  have h₂ : log (1+K) ≤ K := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+K)]
  linarith [mul_le_mul_of_nonneg_left h₁ hk.le,mul_le_mul_of_nonneg_left h₂ he'.le,
    mul_le_mul_of_nonneg_left hed hk.le]

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem weak_result (he : positiveTime T.ε) (hk : 0 < K) (hd : 0 < D)
    (hu : T.rough D) (hr : T.recovery W K μ s) (hp : p ∈ Icc T.c T.b)
    (hc : 2*K + (D+|C₀|) ≤ C) : T.weakMargin W o p C₀ C s := by
  intro hl ht x hx v hv
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  have hh : T.pass o W s := ht.imp_right fun hb => ⟨T.b,right_mem_Icc.mpr h.sep.cb.le,hb⟩
  have hf : T.sufficient W o p (-(|C₀| * T.Δ)) := by
    intro i hi
    linarith [hl i hi,mul_le_mul_of_nonneg_right (le_abs_self C₀) (he.1.trans_le (h.eps_delta he)).le]
  have hm := h.rough_Q he.1 hu hp hx hf
  rw [sub_neg_eq_add,← add_mul] at hm
  exact (((hr.2 o).2.1 hh x hx').1.2.2 v hv).trans
    ((weak_log he (h.eps_delta he) hk (by positivity) (h.Qpos o W hx').le hm).trans
      (mul_le_mul_of_nonneg_right hc (he.1.trans_le (h.eps_delta he)).le))


theorem fixed_result (he : 0 < T.ε) (hs : 0 < σ) (hk : 0 < K) (hr : T.recovery W K μ s)
    (hp : p ∈ Icc T.c T.b) (hc : K ≤ C) (h₁ : exp (-3*σ/(4*T.ε)) ≤ s)
    (h₂ : K * exp (-(σ/4)/T.ε) ≤ 1)
    (hh : ∀ x ∈ Icc p T.b, T.Q o W x ≤ exp (-3*σ/(4*T.ε))) :
    ∀ x ∈ Icc p T.b, T.Q o W x ≤ exp (-3*σ/(4*T.ε)) ∧
      T.ordering x (exp (σ/(2*T.ε))) ∧
      twoSided (T.Ux x * (T.correctedY x)⁻¹) (C * exp (-σ/(2*T.ε))) := by
  have hq := (hh _ (left_mem_Icc.mpr hp.2)).trans h₁
  intro x hx
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  have hQ := h.Qpos o W hx'
  have ho := ((hr.2 o).2.2 p hp hq x hx).2
  have ht := ((hr.2 o).2.1 (.inr ⟨p,hp,hq⟩) x hx').2.2
  refine ⟨hh _ hx,ho.weaken (one_lt_exp_iff.mpr (by positivity))
    (margin_order hQ hk h₂ (hh _ hx)), ht.mono ?_⟩
  apply mul_le_mul hc ((hh _ hx).trans (exp_le_exp.mpr ?_)) hQ.le (hk.le.trans hc)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Terminal.data
end Crossing

