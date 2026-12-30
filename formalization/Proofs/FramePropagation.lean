module

public import Proofs.FrameChain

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

theorem remove_frame (hj : j ≤ n) (hb : 1 ≤ B) {W : Mat n}
    (hx : X.det ≠ 0) (hi : ‖X⁻¹‖ ≤ B) (hw : ‖W‖ ≤ B)
    (he : vol j (X * Z) ≤ exp r * vol j W) : vol j Z ≤ B^(2*n) * exp r := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  have hv {U : Mat n} (hu : ‖U‖ ≤ B) : vol j U ≤ B^n :=
    (vol_le_pow _ hj).trans ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans
      (pow_le_pow_right₀ hb hj))
  rw [show Z = X⁻¹*(X*Z) from by
    rw [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),one_mul]]
  apply (vol_mul_le _ _ _).trans
  apply (mul_le_mul (hv hi) (he.trans (mul_le_mul_of_nonneg_left (hv hw) (exp_pos _).le))
    (norm_nonneg _) (by positivity)).trans_eq
  rw [two_mul,pow_add]
  ring

theorem frame_propagation [NeZero n] {ζ : ℂ} {W : Path n}
    (hH : 1 ≤ H) (hj : j ≤ n) (he : 0 < ε)
    (hA : ContinuousOn A (Icc a b)) (hq : pieces P p Q a b)
    (hr : 1 ≤ R) (hz : ‖ζ‖ ≤ R) (hc : ∀ u ∈ Icc a b, ‖Q u - A u‖ ≤ h)
    (hf : ∀ u ∈ Icc a b, framed H j (A u)) (hw : ∀ u, optimal H j (Q u) (W u))
    (hv : ∀ (k : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Icc 0 k) → (∀ i ≤ k, u i ∈ Icc a b) →
      variation W u k ≤ D * (1+pieceCost P p))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    vol j (U (interp A Q ζ) ε x t) ≤ frameCost n H^(2*n) *
      exp ((S A j x t + (x-t)*(rateCost n H * (R*h+ε)))/ε +
        n*frameCost n H*(D*(1+pieceCost P p))) := by
  have h₀ := zero_le_one.trans hH
  have hb := frameCost_one n hH
  have hb' : 0 < frameCost n H := zero_lt_one.trans_le hb
  have hW := fun u => (hw u).bounds h₀
  obtain ⟨F,hF,hd⟩ := fine_rates hA he j ht hx
  have hs := Icc_subset_Icc ht.1 hx.2
  have hx' := hs (right_mem_Icc.mpr hx.1)
  have hInt := Interaction.interp_int (show IntervalIntegrable A volume a b by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hq.1.le]) hq.integrable ζ
  have hY := evolves_U hx.1 (interval_sub hInt ht hx') left_mem_uIcc ε
  have hi := Propagation.sigma_int (hA.mono hs) hx.1 j
  have hg : IntervalIntegrable (fun _ => rateCost n H * (R*h+ε)) volume t x :=
    intervalIntegrable_const
  have hstep := frame_chain (W := W) hF hY he hj (hi.add hg)
    (fun u _ => ⟨(hW u).1,(hW u).2.1⟩) (fun i h u hu =>
      local_rate h₀ hj he.le hr hz (hw _) (hf _ (hs (hF.cut_mem h.le)))
        (hc _ (hs (hF.cut_mem h.le))) (hc _ (hs (hF.cell_sub h hu)))
        (hd i h u hu).1 (hd i h u hu).2)
  rw [intervalIntegral.integral_add hi hg,intervalIntegral.integral_const,smul_eq_mul,
    Volterra.U_self (interval_sub hInt ht hx') left_mem_uIcc,mul_one] at hstep
  apply (remove_frame hj hb (hW x).1 (hW x).2.1 (hW t).2.2 hstep).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left
    (hv F.cells F.cut hF.strict fun i hi => hs (hF.cut_mem hi)) (by positivity)) _)

end Algebraic
end Crossing
