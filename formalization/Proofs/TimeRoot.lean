module

public import Proofs.ChannelLimits

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Passage
variable {w : ℕ → ℝ} {ω α : ℝ}

def timeSum (P : Passage n k) (w : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range (P.starIndex+1),
    w i * exp (2*P.γ i*P.endpoint P.starIndex*t)

def positiveWeight (P : Passage n k) (w : ℕ → ℝ) : Prop :=
  0 < w P.starIndex ∧ ∀ i ≤ P.starIndex, 0 ≤ w i

def mixWeight (P : Passage n k) (ω α : ℝ) (i : ℕ) : ℝ :=
  if i = P.starIndex then (P.d ω i)^2 else if i = 0 then α^2*(P.d ω 0)^2 else 0

theorem mix_weight_pos (hf : P.fixedInput ω) (α : ℝ) : P.positiveWeight (P.mixWeight ω α) := by
  have hs := hf.2.2.2.2.2.2.2 _ le_rfl
  constructor
  · simpa [mixWeight] using pow_pos hs 2
  intro i _
  unfold mixWeight
  split_ifs <;> positivity

theorem mixture_eq (hr : P.rotating ω) (α t : ℝ) :
    P.timeSum (P.mixWeight ω α) t =
      α^2 * (P.d ω 0)^2 * exp (2*P.γ 0*P.endpoint P.starIndex*t) +
      (P.d ω P.starIndex)^2 * exp (2*P.γ P.starIndex*P.endpoint P.starIndex*t) := by
  rw [timeSum,Finset.sum_range_succ,Finset.sum_eq_single 0]
  · simp [mixWeight,hr.1.ne]
  · intro i hi hn
    simp [mixWeight,(Finset.mem_range.mp hi).ne,hn]
  intro h
  exact (h (Finset.mem_range.mpr hr.1)).elim

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem time_pos (hi : i ≤ P.starIndex) : 0 < 2*P.γ i*P.endpoint P.starIndex :=
  mul_pos (mul_pos (by norm_num) (hp.pos (hi.trans_lt hp.star_lt))) (hp.endpoint_pos hp.star_lt)

theorem time_increasing (hw : P.positiveWeight w) : StrictMono (P.timeSum w) := by
  intro s t h
  apply Finset.sum_lt_sum
  · intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_left h.le
      (hp.time_pos hi').le)) (hw.2 i hi')
  exact ⟨_,Finset.mem_range.mpr (Nat.lt_succ_self _),mul_lt_mul_of_pos_left
    (exp_strictMono (mul_lt_mul_of_pos_left h (hp.time_pos le_rfl))) hw.1⟩

theorem time_root (hw : P.positiveWeight w) : ∃! t, P.timeSum w t = 1 := by
  have hc : Continuous (P.timeSum w) := by unfold timeSum;fun_prop
  have h₀ : Tendsto (P.timeSum w) atBot (𝓝 0) := by
    have he (i : ℕ) (hi : i ∈ Finset.range (P.starIndex+1)) :
        Tendsto (fun t => w i*exp (2*P.γ i*P.endpoint P.starIndex*t)) atBot (𝓝 0) := by
      have ht := tendsto_id.const_mul_atBot (hp.time_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      simpa only [Function.comp_def,id_eq,mul_zero] using (tendsto_exp_atBot.comp ht).const_mul (w i)
    unfold timeSum
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ he
  have h₁ : Tendsto (P.timeSum w) atTop atTop := by
    have ht := tendsto_id.const_mul_atTop (hp.time_pos (le_refl P.starIndex))
    apply tendsto_atTop_mono _ ((tendsto_exp_atTop.comp ht).const_mul_atTop hw.1)
    intro t
    exact Finset.single_le_sum (f := fun i => w i*exp (2*P.γ i*P.endpoint P.starIndex*t))
      (fun i hi => mul_nonneg (hw.2 _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (exp_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self P.starIndex))
  obtain ⟨a,ha⟩ := (h₀.eventually_le_const one_pos).exists
  obtain ⟨b,hb⟩ := (h₁.eventually (eventually_ge_atTop 1)).exists
  obtain ⟨t,ht⟩ := intermediate_value_univ a b hc (show (1:ℝ) ∈ _ from ⟨ha,hb⟩)
  exact ⟨t,ht,fun u hu => (hp.time_increasing hw).injective (hu.trans ht.symm)⟩

end bounded
end Passage
end Crossing
