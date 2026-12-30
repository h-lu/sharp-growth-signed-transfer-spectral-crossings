module

public import Proofs.VaryingReturns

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

theorem fixedDriftLimits {n k : ℕ} (P : ℝ → Passage n k) (G : Groups n) (D : RMat n)
    (γ : ℕ → ℝ) (M g σ δ b : ℝ) (hd : 0 < δ) (hb : 1 < b)
    (h : varyingData P G D γ M g σ δ) :
    (∃ C > (0 : ℝ), varyingLosses P G C) ∧ varyingReturns P G γ b := by
  obtain ⟨H,hH,he⟩ := h.estimates hd hb one_pos
  refine ⟨⟨H,hH,h.losses (he.mono fun _ hh => hh.2.1)⟩,?_,?_⟩
  · exact fun _ hx => h.attain hd hb hx
  exact fun _ _ _ _ _ hc hl hx hv => h.accumulate hd hb hc hl hx hv

end Crossing
