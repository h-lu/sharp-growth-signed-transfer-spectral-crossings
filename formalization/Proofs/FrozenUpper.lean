module

public import Proofs.TaylorMesh

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}

abbrev Regularity (n : ℕ) := ℝ → ℝ → ℝ → Path n → Prop

def upper (n : ℕ) (test : Regularity n) (d : ℝ → ℝ) : Prop :=
  ∀ M L K : ℝ, 0 ≤ M → 0 ≤ L → 0 < K → ∃ C > (0 : ℝ), nearZero fun ε =>
    ∀ (a b : ℝ) (A : Path n), a ≤ b → b-a ≤ L → test M a b A →
      ∀ j, frozenDegrees A a b K j → intervalPairs a b fun x t =>
        growth A ε j x t ≤ S A j x t + C * d ε

def approximation (A : Path n) (M a b ε d H : ℝ) : Prop :=
  ContinuousOn A (Icc a b) ∧ (∀ x ∈ Icc a b, ‖A x‖ ≤ M) ∧
    ∃ (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (h : ℝ), pieces P p Q a b ∧
    (∀ x ∈ Icc a b, ‖Q x-A x‖ ≤ h) ∧ h ≤ 1 ∧ h ≤ H*d ∧ ε*pieceCost P p ≤ H*d

theorem log_bound (he : 0 < ε) (hed : ε ≤ d) (hc : 0 < C) (hv : 0 < x)
    (hh : h ≤ H*d) (hp : ε*s ≤ H*d)
    (hl : exp (-y/ε) * x ≤ C * exp (C*s+C*1*h/ε)) :
    ε * log x ≤ y + C*(1+2*H)*d := by
  have h₁ := log_le_log (mul_pos (exp_pos _) hv) hl
  rw [log_mul (exp_pos _).ne' hv.ne',log_exp,log_mul hc.ne' (exp_pos _).ne',log_exp] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne',mul_add ε,mul_add ε,mul_div_cancel₀ _ he.ne'] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left (log_le_self hc.le) he.le).trans
    (mul_le_mul_of_nonneg_right hed hc.le)
  linarith [mul_le_mul_of_nonneg_left hh hc.le,mul_le_mul_of_nonneg_left hp hc.le]

theorem of_approximation {test : Regularity n} {d : ℝ → ℝ} (hn : 0 < n)
    (h : ∀ M L : ℝ, 0 ≤ M → 0 ≤ L → ∃ H : ℝ, 0 ≤ H ∧ nearZero fun ε =>
      positiveTime ε ∧ ε ≤ d ε ∧ ∀ (a b : ℝ) (A : Path n), a ≤ b → b-a ≤ L →
        test M a b A → approximation A M a b ε (d ε) H) :
    upper n test d := by
  intro M L K hM hL hK
  obtain ⟨H,hH,ht⟩ := h M L hM hL
  obtain ⟨C,hC,hb⟩ := polynomialBackground n K M L hn hK hM hL
  refine ⟨C*(1+2*H),by positivity,?_⟩
  filter_upwards [ht] with ε he
  intro a b A hab hl ha j hj t hm x hx
  obtain ⟨hc,hm',P,p,Q,h,hq,hQ,h₁,h₂,h₃⟩ := he.2.2 a b A hab hl ha
  have hstep := hb a b ε h 1 1 A Q P p hab hl he.1 hc hm' hq hQ h₁ le_rfl norm_one.le
    j hj t hm x hx
  rw [show interp A Q 1 = A by simp [interp]] at hstep
  have hi : IntervalIntegrable A volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hj' : j ≤ n := hj.elim (fun H => H.1 ▸ hn) (fun H => H.1.2)
  exact log_bound he.1.1 he.2.1 hC (Propagation.vol_positive hab hi hj' hm hx ε) h₂ h₃ hstep

end Frozen
end Crossing
