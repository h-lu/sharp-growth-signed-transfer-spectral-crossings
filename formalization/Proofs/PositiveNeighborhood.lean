module

public import Proofs.ConnectorMap
public import Proofs.PivotUniform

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

namespace Coupling
variable {J : RMat n} [NeZero n]

def good (n k : ℕ) : Set (Data n k) :=
  ⋂ j : Icc 1 n, ⋂ I : Index n j.val, ⋂ H : Index n j.val,
    {z | z.2.2.2 < (wedge j.val (unpack z).connector I H).re}

theorem good_open (n k : ℕ) [NeZero n] : IsOpen (good n k) := by
  unfold good
  apply isOpen_iInter_of_finite
  intro j
  refine isOpen_iInter_of_finite fun I => isOpen_iInter_of_finite fun H => ?_
  exact isOpen_lt (by fun_prop)
    (Complex.continuous_re.comp ((continuous_minor I H).comp (continuous_map n k)))

theorem neighborhood (k : ℕ) (M : ℝ) (hj : tridiagonal J) :
    ∃ r > (0:ℝ), ∀ P : Passage n k, ‖P.D‖ ≤ M → (∀ i, |P.ξ i| ≤ M) →
      P.B ∈ Metric.ball J r → |P.σ| < r → positiveMinors P.connector (r/2) := by
  let E := Metric.closedBall (0 : RMat n × (Fin k → ℝ)) M
  let p : RMat n × ℝ × ℝ := (J,0,0)
  have hsub : E ×ˢ {p} ⊆ good n k := by
    rintro ⟨z,w⟩ ⟨_,hw⟩
    change w = p at hw
    subst w
    apply mem_iInter.mpr
    intro j
    refine mem_iInter.mpr fun I => mem_iInter.mpr fun H => ?_
    change 0 < (wedge _ (unpack (z,p)).connector I H).re
    rw [Passage.connector_zero (P := unpack (z,p)) rfl]
    exact Jacobi.strict_minor hj j.property.2 I H (profile_mass _)
  obtain ⟨U,V,_,ho,he,hp,hg⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    isCompact_singleton (good_open n k) hsub
  obtain ⟨r,hr,hrv⟩ := Metric.isOpen_iff.mp ho p (hp (mem_singleton p))
  refine ⟨r,hr,?_⟩
  intro P hD hξ hB hs
  have hm : 0 ≤ M := (norm_nonneg P.D).trans hD
  have he' : (P.D,P.ξ) ∈ U := by
    apply he
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le hD ((pi_norm_le_iff_of_nonneg hm).mpr hξ)
  have hv : (P.B,P.σ,r/2) ∈ V := by
    apply hrv
    simp only [p,Metric.mem_ball,Prod.dist_eq,dist_zero_right,norm_eq_abs,max_lt_iff]
    exact ⟨hB,hs,by rw [abs_of_pos (by positivity : 0 < r/2)];linarith⟩
  have h' := hg (mk_mem_prod he' hv)
  refine ⟨real_connector P,?_⟩
  intro j hj I H
  exact le_of_lt (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp h' ⟨j,hj⟩) I) H)

end Coupling
end Crossing
