module

public import Proofs.FrameControl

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

def rateCost (n : ℕ) (H : ℝ) := 1 + 4*compoundCost n * frameCost n H ^ 2

theorem rateCost_pos (n : ℕ) (H : ℝ) : 0 < rateCost n H := by
  have := compoundCost_pos n
  unfold rateCost
  positivity

theorem optimal.perturb {U V : Mat n} (ho : optimal H j Z X)
    (hH : 0 ≤ H) (hj : j ≤ n) (hu : framed H j U)
    (hd : ‖Z-U‖ ≤ h) (hv : ‖V-Z‖ ≤ r) :
    Dissipates j (X*V*X⁻¹) (sigma j U +
      compoundCost n * (frameCost n H*h*frameCost n H) +
      compoundCost n * (frameCost n H*r*frameCost n H)) := by
  obtain ⟨T,hf,ht⟩ := ho
  obtain ⟨L,R,hl,hu⟩ := hu
  rw [inv_eq_right_inv hf.2.2]
  exact (ht L R _ hl (hu.perturb hj (hl.dist hH hd))).perturb hj (hf.dist hH hv)

theorem interp_dist {ζ : ℂ} (hr : 1 ≤ R) (hz : ‖ζ‖ ≤ R)
    (hq : ‖Q t-A t‖ ≤ h) (hq' : ‖Q x-A x‖ ≤ h) (ha : ‖A x-A t‖ ≤ ε) :
    ‖interp A Q ζ x - Q t‖ ≤ 3*R*h + ε := by
  change ‖Q x + ζ • (A x - Q x) - Q t‖ ≤ _
  have h₀ := (norm_nonneg _).trans hq
  have h₁ := le_mul_of_one_le_left h₀ hr
  rw [show Q x + ζ • (A x-Q x) - Q t =
      ζ • (A x-Q x) + ((Q x-A x) + ((A x-A t) + (A t-Q t))) by abel]
  have h₂ : ‖ζ • (A x-Q x)‖ ≤ R*h := by
    rw [norm_smul,norm_sub_rev]
    exact mul_le_mul hz hq' (norm_nonneg _) ((norm_nonneg _).trans hz)
  have h₃ : ‖A t-Q t‖ ≤ h := by rwa [norm_sub_rev]
  exact (norm_add_le _ _).trans ((add_le_add h₂ ((norm_add_le _ _).trans
    (add_le_add hq' ((norm_add_le _ _).trans (add_le_add ha h₃))))).trans (by linarith))

theorem local_rate {ζ : ℂ} (hH : 0 ≤ H) (hj : j ≤ n) (he : 0 ≤ ε)
    (hr : 1 ≤ R) (hz : ‖ζ‖ ≤ R) (ho : optimal H j (Q t) X)
    (hu : framed H j (A t)) (hq : ‖Q t-A t‖ ≤ h) (hq' : ‖Q x-A x‖ ≤ h)
    (ha : ‖A x-A t‖ ≤ ε) (hs : sigma j (A t) ≤ sigma j (A x)+ε) :
    Dissipates j (X * interp A Q ζ x * X⁻¹)
      (sigma j (A x) + rateCost n H * (R*h+ε)) := by
  apply (ho.perturb hH hj hu hq (interp_dist hr hz hq hq' ha)).mono
  have h₀ := (norm_nonneg _).trans hq
  have h₁ := le_mul_of_one_le_left h₀ hr
  have hc := compoundCost_pos n
  unfold rateCost
  have : 0 ≤ compoundCost n * (frameCost n H)^2 * (R*h-h+3*ε) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

theorem fine_rates (hA : ContinuousOn A (Icc a b)) (he : 0 < ε) (j : ℕ)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    ∃ F : Mesh, F.onInterval t x ∧ ∀ i < F.cells, ∀ u ∈ Icc (F.cut i) (F.cut (i+1)),
      ‖A u-A (F.cut i)‖ ≤ ε ∧ sigma j (A (F.cut i)) ≤ sigma j (A u)+ε := by
  have hc := (continuous_sigma n j).comp_continuousOn hA
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hA.prodMk hc)) ε he
  obtain ⟨hp,hf,-⟩ := Mesh.grid_spec hx.1 (half_pos hd)
  exact ⟨_,hp,fun i hi u hu => by
    have hs := Icc_subset_Icc ht.1 hx.2
    have hv := hd' u (hs (hp.cell_sub hi hu)) _ (hs (hp.cut_mem hi.le))
      (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
          exact (sub_le_sub_right hu.2 _).trans_lt
            ((hf i hi).trans_lt (half_lt_self hd)))
    rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,Real.dist_eq] at hv
    exact ⟨hv.1.le,by have := (abs_lt.mp hv.2).1; simp only [Function.comp_apply] at this; linarith⟩⟩

end Algebraic
end Crossing
