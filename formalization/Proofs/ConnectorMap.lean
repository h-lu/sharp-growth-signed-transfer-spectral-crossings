module

public import Proofs.ZeroWidth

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

theorem continuous_cx (n : ℕ) : Continuous (cx (n := n)) := by
  refine continuous_matrix fun i j => ?_
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_id))

namespace Coupling

abbrev Data (n k : ℕ) := (RMat n × (Fin k → ℝ)) × RMat n × ℝ × ℝ

def unpack (z : Data n k) : Passage n k :=
  ⟨⟨0,fun _ => 0⟩,z.1.1,fun _ => 0,z.2.1,z.1.2,z.2.2.1⟩

theorem bound {z : Data n k} (h : ‖z‖ ≤ M) : unpack z ∈ Passage.box n k M := by
  simp only [Prod.norm_def,max_le_iff] at h
  exact ⟨h.1.1,h.2.1,fun i => (norm_le_pi_norm z.1.2 i).trans h.1.2,h.2.2.1⟩

theorem field (n k : ℕ) (t : ℝ) : Continuous (fun z : Data n k => (unpack z).central t) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  have h₁ := continuous_cx n
  have h₂ : Continuous (NormedSpace.exp : Mat n → Mat n) := NormedSpace.exp_continuous
  simp only [Passage.central,Passage.free,unpack,profile]
  fun_prop

variable [NeZero n]

theorem continuous_map (n k : ℕ) [NeZero n] :
    Continuous (fun z : Data n k => (unpack z).connector) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨K,_,h⟩ := Whole.control_box n k (‖z‖+1)
  have ht := (h _ (bound (z := z) (le_add_of_nonneg_right zero_le_one))).1
  have he : ∀ᶠ y in 𝓝 z, Whole.controlled (unpack y).central K :=
    ((continuous_norm.tendsto z).eventually (gt_mem_nhds
      (show ‖z‖ < ‖z‖+1 by linarith))).mono fun y hy => (h _ (bound (z := y) hy.le)).1
  rw [ContinuousAt,Passage.connector_eq ht]
  exact (Whole.total_limit ht he (fun t => (field n k t).tendsto z)).congr'
    (he.mono fun _ h' => (Passage.connector_eq h').symm)

theorem real_connector (P : Passage n k) : realMat P.connector := by
  let z : Data n k := ((P.D,P.ξ),P.B,P.σ,0)
  obtain ⟨K,_,h⟩ := Whole.control_box n k ‖z‖
  have hc : Whole.controlled P.central K := (h _ (bound (z := z) le_rfl)).1
  rw [Passage.connector_eq hc]
  exact hc.total_real P.central_real

end Coupling
end Crossing
