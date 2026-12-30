module

public import Proofs.Reached
public import Proofs.PrefixLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

namespace Side

def gapCost (n : ℕ) (B c : ℝ) := 1 + matrixCost n*(B+c⁻¹)

theorem gapCost_pos (n : ℕ) (hb : 0 < B) (hc : 0 < c) : 0 < gapCost n B c := by
  unfold gapCost
  have := matrixCost_pos n
  positivity

theorem rate_budget (he : 0 < ε) (ht : ε ≤ τ) (hB : 0 < B) (hc : 0 < c)
    (hh : K ≤ B + c⁻¹) :
    K * (matrixCost n * exp (τ/ε)) ≤ exp (gapCost n B c * τ/ε) := by
  have hm := matrixCost_pos n
  rw [← mul_assoc,mul_comm K,gapCost,add_mul,one_mul,add_div,exp_add,mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hh hm.le).trans ((le_exp_above _).trans (exp_le_exp.mpr ?_))
  exact (le_div_iff₀ he).mpr (mul_le_mul_of_nonneg_left ht (by positivity))

theorem valid.incident_bounds (hi : inn.valid ε τ B) (he : 0 < ε) (ht : ε ≤ τ)
    (hb : 0 < B) (hc : 0 < c) (hv : ‖v‖ = 1)
    (h₀ : c ≤ ‖restrictVec (act inn.T v) (inn.G.part 0)‖) :
    ‖act (inn.H*inn.T) v‖ ≤ exp (gapCost n B c * τ/ε) ∧
    inn.rate ε 0 ≤ ‖inn.incident ε v‖ * exp (gapCost n B c * τ/ε) := by
  constructor
  · refine ((hi.Hbound.mul hi.Tbound).upper v).trans ?_
    rw [hv,mul_one,mul_comm]
    exact rate_budget he ht hb hc (le_add_of_nonneg_right (by positivity))
  have hq : inn.G.headRows 0 = inn.G.part 0 := by ext;simp
  rw [← act_restrict,← hq] at h₀
  have hle := (mul_le_mul_of_nonneg_left h₀ (inn.rate_pos ε 0).le).trans
    (hi.head_le he hi.1.card_pos inn.T v)
  have hh := hi.Hbound.lower (act (inn.scaleMat ε * inn.T) v)
  rw [← act_mul,← Matrix.mul_assoc,← hi.Vcomm] at hh
  have h := hle.trans hh
  have h' := (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le))
  rw [mul_left_comm,inv_mul_cancel₀ hc.ne',mul_one,← mul_assoc] at h'
  rw [mul_comm ‖inn.incident ε v‖]
  exact h'.trans (mul_le_mul_of_nonneg_right (rate_budget he ht hb hc
    (le_add_of_nonneg_left hb.le)) (norm_nonneg _))

theorem valid.gap_estimates (hi : inn.valid ε τ B) (he : 0 < ε) (ht : ε ≤ τ)
    (hb : 0 < B) (hc : 0 < c) (hg : inn.gapAtEntry g) (hv : ‖v‖ = 1)
    (h₀ : c ≤ ‖restrictVec (act inn.T v) (inn.G.part 0)‖) :
    |ε * log ‖inn.incident ε v‖ - inn.a 0| ≤ gapCost n B c * τ ∧
    ‖inn.incident ε v - cutVec (inn.incident ε v) (inn.G.part 0)‖ ≤
      exp ((2*gapCost n B c * τ-g)/ε) * ‖inn.incident ε v‖ := by
  obtain ⟨h₁,h₂⟩ := hi.incident_bounds he ht hb hc hv h₀
  let z := inn.incident ε v
  let w := act (inn.H*inn.T) v
  have hw (j : Fin n) : ‖z j‖ = inn.rate ε (inn.G.group j) * ‖w j‖ := by
    change ‖act (inn.scaleMat ε*inn.H*inn.T) v j‖ = _
    rw [Matrix.mul_assoc,coord]
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (hi.incoming_ne (norm_ne_zero_iff.mp (by rw [hv];norm_num)))
  have hr := inn.rate_pos ε 0
  constructor
  · have h₃ : ‖z‖ ≤ inn.rate ε 0 * ‖w‖ := by
      rw [← Real.norm_of_nonneg hr.le,← norm_smul,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      apply sqrt_le_sqrt
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [hw,PiLp.smul_apply,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_right (hi.rate_anti he hi.1.card_pos (hi.1.group_lt j)
        (Nat.zero_le _)) (norm_nonneg _)
    have hh := log_exp_ratio hz hr (h₃.trans (mul_le_mul_of_nonneg_left h₁ hr.le)) h₂
    have h := mul_le_mul_of_nonneg_left hh he.le
    rw [← abs_of_pos he,← abs_mul,abs_of_pos he,mul_sub,rate,log_exp,mul_div_cancel₀ _ he.ne',
      mul_div_cancel₀ _ he.ne'] at h
    exact h
  have hg' := exp_pos (-g/ε)
  have h₃ : ‖z - cutVec z (inn.G.part 0)‖ ≤ (inn.rate ε 0 * exp (-g/ε)) * ‖w‖ := by
    rw [← Real.norm_of_nonneg (mul_pos hr hg').le,← norm_smul,EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq]
    apply sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [PiLp.sub_apply,cut_apply]
    split
    · rw [sub_self,norm_zero];exact norm_nonneg _
    rename_i hj
    rw [sub_zero,hw,PiLp.smul_apply,norm_smul,Real.norm_of_nonneg (mul_pos hr hg').le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [rate,rate,← exp_add,← add_div]
    have ha := hg _ ⟨Nat.pos_of_ne_zero (mt Groups.mem_part.mpr hj),hi.1.group_lt j⟩
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) he.le)
  apply h₃.trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₂ hg'.le) h₁ (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [show (2*gapCost n B c * τ-g)/ε = gapCost n B c * τ/ε + (-g/ε) + gapCost n B c * τ/ε
    from by ring,exp_add,exp_add]
  ring
end Side
end Crossing

