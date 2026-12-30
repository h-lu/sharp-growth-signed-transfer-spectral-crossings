module

public import Proofs.Fundamental

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {A : Path n} {x t c : ℝ}

theorem U_period (hp : Function.Periodic A c) (ε x t : ℝ) :
    U A ε (x+c) (t+c) = U A ε x t := by
  apply tsum_congr
  intro k
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [term]
    rw [← intervalIntegral.integral_comp_add_right (fun y => A y * term A ε (t+c) k y) c]
    simp only [hp _, ih]

theorem U_cycles (hc : Continuous A) (hp : Function.Periodic A 1) (ε : ℝ)
    (hx : 0 ≤ x) (k : ℕ) :
    U A ε (x+k) 0 = U A ε x 0 * U A ε 1 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    have h0 : 0 ≤ x + k + 1 := by positivity
    have ht : 1 ∈ uIcc 0 (x+k+1) := by rw [uIcc_of_le h0]; constructor <;> linarith
    rw [← U_compose h0 (hc.intervalIntegrable _ _) left_mem_uIcc ht right_mem_uIcc ε]
    have he := U_period hp ε (x+k) 0
    rw [zero_add] at he
    rw [he, ih, mul_assoc, pow_succ]

theorem integral_cycles {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (x : ℝ) (k : ℕ) :
    (∫ t in (0:ℝ)..(x+k), f t) = (∫ t in (0:ℝ)..x, f t) + k*(∫ t in (0:ℝ)..1, f t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 _)]
    have he := intervalIntegral.integral_comp_add_right (a := 0) (b := x+k) f 1
    simp only [hp _,zero_add] at he
    rw [← he,ih]
    ring

theorem periodic_integral_cost {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1) :
    ∃ C > (0:ℝ), ∀ t : ℝ, 0 ≤ t →
      |(∫ y in (0:ℝ)..t, f y) - (∫ y in (0:ℝ)..1, f y)*t| ≤ C := by
  let g := fun t => (∫ y in (0:ℝ)..t, f y) - (∫ y in (0:ℝ)..1, f y)*t
  have hg : Continuous g :=
    (intervalIntegral.continuous_primitive hc.intervalIntegrable 0).sub
      (continuous_const.mul continuous_id)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc 0 1))
  refine ⟨max 1 M,by positivity,?_⟩
  intro t ht
  let k := ⌊t⌋₊
  have hh := hM (t-k) ⟨sub_nonneg.mpr (Nat.floor_le ht),by
    change t-↑⌊t⌋₊ ≤ (1:ℝ); linarith [Nat.lt_floor_add_one t]⟩
  refine le_trans (le_of_eq ?_) (hh.trans (le_max_right _ _))
  unfold g
  rw [Real.norm_eq_abs]
  congr 1
  have hu := integral_cycles hc hp (t-k) k
  rw [sub_add_cancel] at hu
  rw [hu]
  ring

end Crossing
