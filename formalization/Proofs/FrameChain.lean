module

public import Proofs.FrameRate

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

namespace Algebraic

theorem switch_norm [NeZero n] (hx : X.det ≠ 0) (hb : ‖X⁻¹‖ ≤ B) (Z : Mat n) :
    ‖Z*X⁻¹‖ ≤ exp (B*‖Z-X‖) := by
  have he : Z*X⁻¹ = (Z-X)*X⁻¹ + 1 := by
    rw [sub_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)))
      norm_one.le).trans (add_one_le_exp _))

theorem frame_step [NeZero n] {g : ℝ → ℝ}
    (hab : a ≤ b) (hY : Evolves A ε a b Y) (he : 0 < ε) (hj : j ≤ n)
    (hg : IntervalIntegrable g volume a b)
    (hx : X.det ≠ 0) (hb : ‖X⁻¹‖ ≤ B)
    (hd : ∀ u ∈ Icc a b, Dissipates j (X*A u*X⁻¹) (g u)) (Z : Mat n) :
    vol j (Z * Y b) ≤ exp ((∫ u in a..b, g u)/ε + n*B*‖Z-X‖) * vol j (X * Y a) := by
  have hs : vol j (X * Y b) ≤ exp ((∫ u in a..b, g u)/ε) * vol j (X * Y a) := by
    rw [div_eq_inv_mul,← intervalIntegral.integral_const_mul]
    apply transformed_energy (P := fun _ => X) hab hY (ac_const X a b) (hg.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    refine ⟨0,hasDerivAt_const _ _,hx,?_⟩
    rw [zero_mul,zero_add]
    exact (hd u hu).smul (inv_nonneg.mpr he.le)
  have hn := (norm_nonneg _).trans hb
  apply (vol_change hj hx (by positivity) (switch_norm hx hb Z) (Y b)).trans
  apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq
  rw [← mul_assoc,← exp_add,mul_assoc (n:ℝ),add_comm]

theorem frame_chain [NeZero n] {g : ℝ → ℝ} {W : Path n}
    (hp : F.onInterval a b) (hY : Evolves A ε a b Y) (he : 0 < ε) (hj : j ≤ n)
    (hg : IntervalIntegrable g volume a b)
    (hw : ∀ u ∈ Icc a b, (W u).det ≠ 0 ∧ ‖(W u)⁻¹‖ ≤ B)
    (hd : ∀ i < F.cells, ∀ u ∈ Icc (F.cut i) (F.cut (i+1)),
      Dissipates j (W (F.cut i)*A u*(W (F.cut i))⁻¹) (g u)) :
    vol j (W b * Y b) ≤ exp ((∫ u in a..b, g u)/ε + n*B*variation W F.cut F.cells) *
      vol j (W a * Y a) := by
  suffices h : ∀ k ≤ F.cells, vol j (W (F.cut k) * Y (F.cut k)) ≤
      exp ((∫ u in a..F.cut k, g u)/ε + n*B*variation W F.cut k) * vol j (W a * Y a) by
    simpa only [hp.2.1] using h _ le_rfl
  intro k hk
  induction k with
  | zero => simp [hp.1,variation]
  | succ k ih =>
    have hi : k < F.cells := hk
    have ht := hp.cut_mem hi.le
    have hx := hp.cut_mem hi
    have hs := (hp.2.2 k hi).le
    have h₁ := frame_step hs (hY.restrictIcc ht ⟨hs,hx.2⟩) he hj (interval_sub hg ht hx)
      (hw _ ht).1 (hw _ ht).2 (hd k hi) (W (F.cut (k+1)))
    apply (h₁.trans (mul_le_mul_of_nonneg_left (ih hi.le) (exp_pos _).le)).trans_eq
    rw [← mul_assoc,← exp_add,← intervalIntegral.integral_add_adjacent_intervals
      (interval_sub hg (left_mem_Icc.mpr hp.le) ht) (interval_sub hg ht hx)]
    unfold variation
    rw [Finset.sum_range_succ]
    simp only [Nat.succ_eq_add_one]
    congr 2
    ring

end Algebraic
end Crossing
