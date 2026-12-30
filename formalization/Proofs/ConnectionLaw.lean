module

public import Proofs.IncomingLaw
public import Proofs.LossInputs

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

theorem core_connection (ho : out.valid ε τ B) (hi : inn.valid ε τ B)
    (hb : 0 < B) (he : 0 < ε) (ht : ε ≤ τ) (hz : invBound Z B)
    (hv : Side.vectorCost n B ≤ C) (hm : Side.minorCost n B ≤ C) :
    connectionEstimates out inn Z ε τ C := by
  have hh := he.le.trans ht
  constructor
  · intro v h
    have hn := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [h];norm_num)
    exact ⟨loss_decreasing ho.1 hz.1 he (hi.incoming_ne hn),
      (ho.incident_law hi hb he ht hz hn).mono (mul_le_mul_of_nonneg_right hv hh)⟩
  exact fun _ hj => (ho.minor_law hi hb he ht hz hj.2).mono (mul_le_mul_of_nonneg_right hm hh)

theorem weightedConnection (n : ℕ) (B δ g c : ℝ)
    (hB : 0 < B) (hd : 0 < δ) (hg : 0 < g) (hc : 0 < c) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (out inn : Side n) (Z : Mat n) (ε τ : ℝ),
        0 < ε → ε ≤ τ → out.valid ε τ B → inn.valid ε τ B → invBound Z B →
        connectionEstimates out inn Z ε τ C ∧
        (allRectangles out inn Z δ → degrees n fun j =>
          finiteError (minorMax out inn Z ε j) (out.leading j + inn.leading j) (C*ε)) ∧
        (onIncoming out inn Z δ →
          (τ ≤ η → incomingEstimate out inn Z ε τ g c C) ∧ attainable out inn Z ε C) := by
  obtain ⟨R,hR,hr⟩ := rectangle_law n hB hd
  obtain ⟨η,hη,hi'⟩ := incoming_law n hB hd hg hc
  let C := max R (max (Side.vectorCost n B) (max (Side.minorCost n B)
    (max (Side.gapCost n B c) (max |log (δ/2/B)| (LossPlan.budget n δ B)))))
  refine ⟨C,η,hR.trans_le (le_max_left ..),hη,?_⟩
  intro out inn Z ε τ he ht ho hi hz
  refine ⟨core_connection ho hi hB he ht hz (by simp [C,le_max_iff]) (by simp [C,le_max_iff]),?_,?_⟩
  · exact fun ha j hj => (hr _ _ _ _ _ he ho hi hz ha j hj).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) he.le)
  intro ha
  refine ⟨fun hu => hi' _ _ _ _ _ _ he ht hu ho hi hz ha (by simp [C,le_max_iff])
    (by simp [C,le_max_iff]),?_⟩
  intro l hl
  obtain ⟨v,hv,hs,hw,_⟩ := LossPlan.choose ho hi he hd hB hz ha hl (C := C) (by simp [C,le_max_iff])
  exact ⟨v,hv,hs,hw⟩

namespace Support

theorem realLossLists (n : ℕ) (B δ : ℝ) (hB : 0 < B) (hd : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (out inn : Side n) (Z : Mat n) (ε τ : ℝ),
      0 < ε → ε ≤ τ → out.valid ε τ B → inn.valid ε τ B → invBound Z B →
      realMat Z → realMat inn.H → realMat inn.T → onIncoming out inn Z δ →
      let r := out.G.reach (inn.G.size 0)
      ∀ L : ℕ → EReal, decreasingLosses r L →
        ∃ v : Vec n, realVec v ∧ ‖v‖ = 1 ∧ supported (inn.G.part 0) (act inn.T v) ∧
          realizesLosses r L (lossList out.G Z ε (inn.incident ε v)) (C*ε) := by
  refine ⟨max 1 (LossPlan.budget n δ B),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro out inn Z ε τ he _ ho hi hz hr hh ht ha r L hL
  obtain ⟨v,hv,hs,hw,hr'⟩ := LossPlan.choose ho hi he hd hB hz ha hL (le_max_right 1 _)
  exact ⟨v,hr' hr hh ht,hv,hs,hw⟩

end Support
end Crossing

