module

public import Crossing.Return

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem norm_act_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (v : Vect κ) : ‖act A v‖ ≤ ‖A‖ * ‖v‖ :=
  Matrix.l2_opNorm_mulVec A v

theorem norm_act_sub_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (v w : Vect κ) :
    ‖act A v - act A w‖ ≤ ‖A‖ * ‖v-w‖ := by
  simpa only [act, map_sub] using norm_act_le A (v-w)

/-- A relative enclosure for a positive observation controls its logarithm. -/
theorem log_enclosure {u r h : ℝ} (hr : 0 < r) (hh : 2*h ≤ r) (hu : |u-r| ≤ h) :
    0 < u ∧ |Real.log u - Real.log r| ≤ 2*h/r := by
  have h0 := (abs_nonneg _).trans hu
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  have hu0 : 0 < u := by linarith
  refine ⟨hu0, abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · rw [← Real.log_div hu0.ne' hr.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu0 hr)).trans ?_
    rw [div_sub_one hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  · rw [← Real.log_div hr.ne' hu0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hr hu0)).trans ?_
    rw [div_sub_one hu0.ne', div_le_div_iff₀ hu0 hr]
    nlinarith [mul_nonneg h0 (show 0 ≤ 2*u-r by linarith)]

theorem observationBound {n l : ℕ} (D : Matrix (Fin l) (Fin n) ℂ)
    (z zh : Vec n) (ε h : ℝ) (he : 0 < ε) (hz : ‖zh-z‖ ≤ h) :
    observation D z zh ε h := by
  let r := ‖act D zh‖
  let u := ‖act D z‖
  have hd : |u-r| ≤ ‖D‖*h := by
    refine (abs_norm_sub_norm_le _ _).trans ((norm_act_sub_le D z zh).trans ?_)
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hb := abs_le.mp hd
  refine ⟨max_le (by change r - _ ≤ u; linarith) (norm_nonneg _),
    (by change u ≤ r + _; linarith), ?_⟩
  intro ht
  have hn : 0 ≤ h := (norm_nonneg _).trans hz
  rw [mul_assoc] at ht
  have hr : 0 < r := lt_of_le_of_lt (by positivity) ht
  obtain ⟨hp,hq⟩ := log_enclosure hr ht.le hd
  refine ⟨hp, ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left hq he.le).trans_eq (by ring)

end Crossing
