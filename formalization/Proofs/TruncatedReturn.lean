module

public import Proofs.ShiftPrediction
public import Proofs.CapLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows
variable {M₁ : ℝ}

open Terminal

theorem truncatedRowReturn (n m : ℕ) (s M L ρ M₁ g F H₀ C₀ M₂ δ κ K : ℝ)
    (h : parameters n m s M L ρ) (hk : 0 < κ) :
    ∃ (C C₁ : ℝ), 0 < C ∧ 0 < C₁ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M₁ L g F H₀ →
        admissible m s M L ρ T.a T.b T.A →
        let tol := Real.exp (-(2*M*L+1)/ε)
        (∃ P : Mesh, P.onInterval T.a T.b ∧ P.budget m L C (scale m s ε) ε ∧
          ‖truncOne P T.A ε (longDegree C₁ ε) T.b T.a - T.Ux T.b‖ ≤ tol) ∧
        ∀ Z : Mat n, ‖Z - T.Ux T.b‖ ≤ tol → ∀ W, T.majorizes W →
          T.inputApprox Z W C ∧
          ∀ p ∈ Icc T.c T.b, (T.Q .largest W p ≤ C₀*ε ∨ T.Q .selected W p ≤ C₀*ε) →
            T.predictedReturn (T.Yof Z) p κ K C ∧
            (simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
              T.predictedReturn (T.phaseYof Z) p κ K C) := by
  have hM := h.bounds.1
  have hL := h.bounds.2.1
  obtain ⟨A,_,P,hA,_,hP,hN⟩ := diskAndTruncation n m s M L ρ h
  obtain ⟨C₁,hC₁,h₁⟩ := hN (3*M*L+1) (by positivity)
  obtain ⟨D,hd,hD⟩ := terminal_predictions n M₁ (L+1) g F H₀ (2*|C₀|) M₂ δ
  let C := max A (max (6*n) (returnCost (2+2*D) M₁ κ K))
  have hCA : A ≤ C := le_max_left ..
  have hCn : 6*(n:ℝ) ≤ C := le_max_of_le_right (le_max_left ..)
  have hCr : returnCost (2+2*D) M₁ κ K ≤ C := le_max_of_le_right (le_max_right ..)
  have hτ : Tendsto (fun ε => C*tiny ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,tiny] using (small_exp one_pos).const_mul C
  refine ⟨C,C₁,hA.trans_le hCA,hC₁,?_⟩
  unfold nearZero
  filter_upwards [near_pos,hP,h₁,hD,exp_small_eps one_pos,
    (small_exp one_pos).eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hτ.eventually_lt_const zero_lt_one] with ε he h₀ h₁' h₂ hε h₃ h₄
  intro T hT ht ha
  subst ε
  dsimp only
  constructor
  · obtain ⟨hi,hb,_⟩ := h₀ _ _ _ ha
    exact ⟨_,hi,hb.enlarge (scale_pos _ _ he) he hCA,coarse_truncation h he ha (h₁' _ _ _ ha)⟩
  intro Z hz W hw
  have hi := ht.input_approx he hM hL ha hz hw h₃.le hCn h₄.le
  have hm : ‖T.multiplier Z - 1‖ ≤ 1/2 := (show ‖T.multiplier Z - 1‖ ≤ tiny T.ε from hi.2.1).trans h₃.le
  refine ⟨hi,?_⟩
  intro p hp hq
  have hh := h₂ (T.expanded Z) rfl (ht.expanded_data hm) (T.enlarged W)
    (ht.expanded_cap he h₃.le hi) p hp (hq.imp
      (ht.expanded_pass he h₃.le hi h₄.le hp) (ht.expanded_pass he h₃.le hi h₄.le hp))
  have hv : 0 < 2+2*D := by positivity
  refine ⟨ht.true_return he hv hp (ht.shifted_predict he h₃.le hε hi hp hh.1
    (fun _ _ => congrFun (ht.expanded_Y he hm) _)) hCr hk,?_⟩
  intro hs hf
  exact ht.true_return he hv hp (ht.shifted_predict he h₃.le hε hi hp
    (hh.2 (hs.change (ht.expanded_eq Z)) (hf.change (ht.expanded_eq Z)))
    (fun _ hx => ht.expanded_phase he hm hx)) hCr hk

end Crossing

