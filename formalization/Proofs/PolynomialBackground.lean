module

public import Proofs.KreissFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

theorem polynomialBackground (n : ℕ) (K M L : ℝ) (hn : 0 < n)
    (hK : 0 < K) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ (a b ε h R : ℝ) (ζ : ℂ) (A Q : Path n) (P : Mesh) (p : ℕ → ℕ),
      a ≤ b → b-a ≤ L → positiveTime ε → ContinuousOn A (Icc a b) →
      (∀ x ∈ Icc a b, ‖A x‖ ≤ M) → pieces P p Q a b →
      (∀ x ∈ Icc a b, ‖Q x - A x‖ ≤ h) → h ≤ 1 → 1 ≤ R → ‖ζ‖ ≤ R →
      ∀ j, frozenDegrees A a b K j → intervalPairs a b fun x t =>
        Real.exp (-S A j x t/ε) * vol j (U (interp A Q ζ) ε x t) ≤
          C * Real.exp (C * pieceCost P p + C*R*h/ε) := by
  -- The variation estimate is uniform even without an a priori radius for A.
  clear hM hL
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨H,hH,hm⟩ := Support.kreissMetric n K hn hK
  let B := max 1 (max K (√H))
  have hb : 1 ≤ B := le_max_left _ _
  have hk : K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hs : √H ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,he⟩ := Algebraic.frame_estimate n hb L
  refine ⟨C,hC,?_⟩
  intro a b ε h R ζ A Q P p _ hl hε ha _ hp hc _ hr hz j hj
  have hj' : j ≤ n := hj.elim (fun H => H.1 ▸ hn) (fun H => H.1.2)
  apply he a b ε h R ζ A Q P p hl hε.1 ha hp hc hr hz j hj'
  intro u hu
  rcases hj with ⟨rfl,hf⟩ | ⟨_,hf⟩
  · obtain ⟨U,hU,hd⟩ := hm _ (hf u hu)
    exact Kreiss.metric_framed hH.le hs hb hU hd
  obtain ⟨S,d,hi,hb',he'⟩ := hf u hu
  exact Algebraic.diagonal_framed hb hi (hb'.trans hk) he'

end Crossing
