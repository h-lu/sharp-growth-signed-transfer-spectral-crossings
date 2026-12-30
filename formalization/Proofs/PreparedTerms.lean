module

public import Proofs.PreparedVectors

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

namespace Passage.bounded
variable {ω : ℝ} {W : ℕ → Vec n} {a₀ : ℕ → ℝ}
  (hp : P.bounded M g)
include hp

theorem combination_part (hf : P.fixedInput ω) (hw : P.prepared W)
    (hi : i ≤ P.starIndex) (a₀ : ℕ → ℝ) :
    Tendsto (fun l : ℝ => exp (l*P.action i (P.endpoint P.starIndex)) •
      P.amplitude i (P.combination a₀ W l)) atTop (𝓝 (a₀ i • P.amplitude i (W i))) := by
  let z := P.endpoint P.starIndex
  let J := Finset.range (P.starIndex+1)
  let F (j : ℕ) (l : ℝ) := exp (l*P.action i z) •
    P.amplitude i ((a₀ j * exp (-l*P.action j z)) • W j)
  have ht (j : ℕ) (hj : j ∈ J) :
      Tendsto (F j) atTop (𝓝 (if j = i then a₀ i • P.amplitude i (W i) else 0)) := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have he (l : ℝ) : F j l = (a₀ j * exp (-l*(P.action j z-P.action i z))) •
        P.amplitude i (W j) := by
      unfold F
      rw [amplitude_scale,smul_smul,mul_left_comm,← exp_add,
        show l*P.action i z + -l*P.action j z = -l*(P.action j z-P.action i z) by ring]
    simp_rw [show F j = _ from funext he]
    rcases lt_trichotomy j i with h|rfl|h
    · rw [ite_eq_right h.ne]
      have hd := tendsto_decay tendsto_id
        (sub_pos.mpr (hp.action_strict (hi.trans_lt hp.star_lt) h (hp.endpoint_pos hp.star_lt)))
      simpa only [id_eq,mul_zero,zero_smul,z] using
        (hd.const_mul (a₀ j)).smul (tendsto_const_nhds (x := P.amplitude i (W j)))
    · simp
    simp [hw.lower hf hj' h,h.ne']
  have hall := tendsto_finsetSum J ht
  have hj : i ∈ J := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  rw [Finset.sum_ite_eq',ite_eq_left hj] at hall
  simp only [combination,amplitude_sum,Finset.smul_sum]
  exact hall

theorem prepared_part (hf : P.fixedInput ω) (hw : P.prepared W)
    (ha : a₀ P.starIndex = 1) (hi : i ≤ P.starIndex) :
    Tendsto (fun l : ℝ => exp (l*P.action i (P.endpoint P.starIndex)) •
      P.amplitude i (unit (P.combination a₀ W l))) atTop
      (𝓝 (P.amplitude i (a₀ i • W i))) := by
  have hn := (hp.combination_limit ha hw).norm
  rw [hf.2.1] at hn
  have ht := (hn.inv₀ one_ne_zero).smul (hp.combination_part hf hw hi a₀)
  rw [inv_one,one_smul] at ht
  rw [amplitude_scale]
  apply ht.congr
  intro l
  rw [unit,amplitude_scale,smul_comm]

theorem unit_combination (hf : P.fixedInput ω) (hw : P.prepared W) (ha : a₀ P.starIndex = 1) :
    Tendsto (fun l : ℝ => unit (P.combination a₀ W l)) atTop (𝓝 P.w) := by
  have h := hp.combination_limit ha hw
  have hn := h.norm
  rw [hf.2.1] at hn
  simpa only [unit,inv_one,one_smul] using (hn.inv₀ one_ne_zero).smul h

end Passage.bounded
end Crossing
