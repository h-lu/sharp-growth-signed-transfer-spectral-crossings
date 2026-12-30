module

public import Proofs.IntervalPair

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

theorem positiveCouplings (n k : ℕ) (J : RMat n) (M g : ℝ) (hJ : tridiagonal J) :
    ∃ (r σ₀ δ : ℝ), 0 < r ∧ 0 < σ₀ ∧ 0 < δ ∧
    ∀ (G : Groups n) (D : RMat n) (γ : ℕ → ℝ), driftClass G D γ M g →
      (∀ B ∈ Metric.ball J r, ∀ σ ∈ Ioo 0 σ₀, ∀ ξ : Fin k → ℝ, (∀ i, |ξ i| ≤ M) →
        let P : Passage n k := ⟨G,D,γ,B,ξ,σ⟩
        positiveMinors P.connector δ) ∧
      ∃ O : Set (RMat n), IsOpen O ∧ O ⊆ Metric.ball J r ∧ Metric.ball J r ⊆ closure O ∧
        ∀ B ∈ O, ∀ σ ∈ Ioo 0 σ₀, ∀ ξ : Fin k → ℝ, ∀ ε, positiveTime ε →
          generates ((⟨G,D,γ,B,ξ,σ⟩ : Passage n k).A ε) := by
  by_cases hn : n = 0
  · refine ⟨1,1,1,one_pos,one_pos,one_pos,?_⟩
    intro G D γ hd
    exact ((show 0 < n from hd.1.dim_pos).ne' hn).elim
  let := NeZero.mk hn
  obtain ⟨r,hr,h⟩ := Coupling.neighborhood k M hJ
  refine ⟨r,r,r/2,hr,hr,by positivity,?_⟩
  intro G D γ hd
  obtain ⟨U,ho,hu,hf⟩ := Coupling.full_locus (Coupling.nonscalar hd)
  refine ⟨?_,Metric.ball J r ∩ U,Metric.isOpen_ball.inter ho,inter_subset_left,?_,?_⟩
  · intro B hB σ hs ξ hξ P
    exact h P hd.2.2.2.1 hξ hB (by rw [abs_of_pos hs.1];exact hs.2)
  · exact fun B hB => Metric.isOpen_ball.inter_closure ⟨hB,hu B⟩
  intro B hB σ hs ξ ε he
  exact Coupling.interval_full (P := ⟨G,D,γ,B,ξ,σ⟩) (hf B hB.2) hs.1 he.1

end Crossing
