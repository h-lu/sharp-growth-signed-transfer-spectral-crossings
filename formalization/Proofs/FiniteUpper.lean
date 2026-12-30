module

public import Proofs.FrozenUpper
public import Proofs.FrameSpectrum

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

def step (s ε : ℝ) := ε^(1/(1+s))

theorem step_balance (hs : 0 < s) (he : positiveTime ε) :
    0 < step s ε ∧ step s ε ≤ 1 ∧ step s ε ^ s = smoothRate s ε ∧
      step s ε * smoothRate s ε = ε ∧ ε ≤ smoothRate s ε := by
  have hp := he.1
  have hδ : 0 < step s ε := by unfold step;positivity
  have h₁ : step s ε ≤ 1 := rpow_le_one hp.le he.2.le (by positivity)
  have h₂ : step s ε ^ s = smoothRate s ε := by
    rw [step,smoothRate,← rpow_mul hp.le,one_div,inv_mul_eq_div]
  have h₃ : step s ε * smoothRate s ε = ε := by
    rw [step,smoothRate,← rpow_add hp,← add_div,div_self (by positivity : 1+s ≠ 0),rpow_one]
  exact ⟨hδ,h₁,h₂,h₃,h₃.symm.le.trans
    (mul_le_of_le_one_left (by unfold smoothRate;positivity) h₁)⟩

theorem smooth_power (he : 0 < ε) (hβ : 0 < β) (k : ℕ) :
    ε * (step (k+β) ε)⁻¹ ^ (1+(k:ℝ)+β) = 1 := by
  rw [add_assoc,inv_rpow (by unfold step;positivity),step,← rpow_mul he.le,
    one_div,inv_mul_cancel₀ (by positivity : 1+((k:ℝ)+β) ≠ 0),rpow_one,mul_inv_cancel₀ he.ne']

theorem finite_approximation (hβ : 0 < β) (he : positiveTime ε) (hM : 0 ≤ M)
    (hab : a ≤ b) (hl : b-a ≤ L) (ha : cs k β M a b A)
    (hm : M*smoothRate (k+β) ε ≤ 1) :
    approximation A M a b ε (smoothRate (k+β) ε) (max M ((L+1)*(1+k))) := by
  let δ := step (k+β) ε
  let d := smoothRate (k+β) ε
  obtain ⟨hδ,_,hs,hd,hed⟩ := step_balance (by positivity : 0 < k+β) he
  have hh : 0 < d := he.1.trans_le hed
  have h₀ : 0 < δ := hδ
  have ho (t) (ht : t ∈ Icc a b) (y) (hy : y ∈ Icc t b) (hl : y-t ≤ δ) :
      ‖iteratedDerivWithin k A (Icc a b) y - iteratedDerivWithin k A (Icc a b) t‖ ≤ M*δ^β := by
    apply (ha.2.2 y ⟨ht.1.trans hy.1,hy.2⟩ t ht).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (sub_nonneg.mpr hy.1) hl hβ.le) hM
  have hr : M*δ^β*δ^k/(k.factorial:ℝ) ≤ M*d := by
    apply (div_le_self (by positivity) (by exact_mod_cast (Nat.factorial_pos k : 1 ≤ k.factorial))).trans_eq
    rw [mul_assoc,← rpow_natCast,← rpow_add h₀,add_comm β]
    exact congrArg (M*·) hs
  obtain ⟨P,Q,hp,hq,hc⟩ := approximate hab hδ (by positivity) (by positivity) ha.1 ho hr
  refine ⟨ha.1.continuousOn,fun x hx => by simpa using ha.2.1 0 (Nat.zero_le _) _ hx,
    P,_,Q,M*d,hp,hq,hm,mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le,?_⟩
  apply (mul_le_mul_of_nonneg_left hc he.1.le).trans
  have ht : ε*((b-a)/δ+1) ≤ (L+1)*d := by
    rw [mul_add,mul_one,← mul_div_assoc,show ε*(b-a)/δ = (b-a)*d by
      rw [← hd];change δ*d*(b-a)/δ = _;field_simp,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hl hh.le) hed
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)

theorem finite_upper (hn : 0 < n) (k : ℕ) (hβ : 0 < β) :
    upper n (cs k β) (smoothRate (k+β)) := by
  apply of_approximation hn
  intro M L hM hL
  have ht := (pos_power_tends (by positivity : 0 < (k+β)/(1+(k+β)))).const_mul M
  rw [mul_zero] at ht
  refine ⟨max M ((L+1)*(1+k)),by positivity,?_⟩
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    ht.eventually_lt_const zero_lt_one] with ε he he' hm
  have hp : positiveTime ε := ⟨he,he'⟩
  exact ⟨hp,(step_balance (by positivity : 0 < k+β) hp).2.2.2.2,fun a b A hab hl ha =>
    finite_approximation hβ hp hM hab hl ha hm.le⟩

end Frozen
end Crossing
