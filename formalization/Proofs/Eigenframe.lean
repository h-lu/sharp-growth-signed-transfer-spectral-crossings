module

public import Proofs.Fixed

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Simple
open Adapt Propagation
variable {n : ℕ} {M ρ K d : ℝ} {A B S T : Mat n}

/-- As the regularization parameter tends to zero, a bounded sequence
of frames for m=1 yields a genuine diagonalizing change of basis. -/
theorem exact_diagonal [NeZero n] (W : Bounds n 1 M ρ) (hA : Good 1 M ρ A) :
    ∃ (S : Mat n) (u : Fin n → ℂ), S.det ≠ 0 ∧ ‖S‖ ≤ W.maxSize ∧
      ‖S⁻¹‖ ≤ invCost n ∧ Matrix.diagonal u * S = S * A := by
  let r := fun k : ℕ => 1 / ((k:ℝ)+1)
  have hr : ∀ k, r k ∈ Ioc (0:ℝ) 1 := fun k =>
    ⟨by unfold r; positivity, (one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left (Nat.cast_nonneg k))).trans (by norm_num)⟩
  let F := fun k => Classical.choice (frame_exists A (hr k).1)
  let f := fun k => ((F k).S A, ((F k).S A)⁻¹, (F k).d)
  let H := Metric.closedBall (0 : Mat n) W.maxSize ×ˢ Metric.closedBall (0 : Mat n) (invCost n)
    ×ˢ Metric.closedBall (0 : Fin n → ℂ) (M + spread n)
  have hc : IsCompact H := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hf : ∀ k, f k ∈ H := by
    intro k
    have h0 := W.frame_bound hA (hr k) (F k)
    have h1 := (F k).inverse_le (hr k).1
    have h2 : ‖(F k).d‖ ≤ M + spread n :=
      (pi_norm_le_iff_of_nonneg (add_nonneg ((norm_nonneg _).trans hA.1) (spread_pos _).le)).mpr
        fun i => (F k).D.node_bound hA.1 (hr k).2 _
    simp only [Nat.sub_self,pow_zero,div_one] at h0
    simpa only [H,f,mem_prod,Metric.mem_closedBall,dist_zero_right] using And.intro h0 ⟨h1,h2⟩
  obtain ⟨⟨S,T,u⟩,hm,φ,hφ,ht⟩ := hc.tendsto_subseq hf
  have hs : Tendsto (fun k => (F (φ k)).S A) atTop (𝓝 S) := ht.fst_nhds
  have hi : Tendsto (fun k => ((F (φ k)).S A)⁻¹) atTop (𝓝 T) := ht.snd_nhds.fst_nhds
  have hu : Tendsto (fun k => (F (φ k)).Z) atTop (𝓝 (Matrix.diagonal u)) :=
    (continuous_id'.matrix_diagonal.tendsto _).comp ht.snd_nhds.snd_nhds
  have he : S*T = 1 := tendsto_nhds_unique_of_eventuallyEq (hs.mul hi) tendsto_const_nhds
    (Eventually.of_forall fun k => Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (F (φ k)).det_ne))
  have hz : ‖Matrix.diagonal u * S - S * A‖ ≤ matrixCost n * 0 :=
    le_of_tendsto_of_tendsto' ((hu.mul hs).sub (hs.mul tendsto_const_nhds)).norm
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul (matrixCost n))
      (fun k => (F (φ k)).generator_base (hr (φ k)).1)
  simp only [H,mem_prod,Metric.mem_closedBall,dist_zero_right] at hm
  rw [mul_zero] at hz
  have hz' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  exact ⟨S,u,Matrix.det_ne_zero_of_right_inverse he,hm.1,
    (Matrix.inv_eq_right_inv he).symm ▸ hm.2.1,hz'⟩


structure Chart (A : Mat n) (K : ℝ) where
  S : Mat n
  u : Fin n → ℂ
  unit : ∀ i, ‖S i‖ = 1
  inverse : S.det ≠ 0
  bound : ‖S⁻¹‖ ≤ K
  diag : Matrix.diagonal u * S = S * A

theorem Chart.norm_bound (F : Chart A K) : ‖F.S‖ ≤ matrixCost n := by
  have h := norm_of_entries (A := F.S) zero_le_one
    (fun i j => (norm_le_pi_norm (F.S i) j).trans_eq (F.unit i))
  rwa [mul_one] at h

theorem row_nonzero (hi : S.det ≠ 0) (i : Fin n) : ‖S i‖ ≠ 0 := by
  intro h
  exact hi (Matrix.det_eq_zero_of_row_eq_zero i (fun j =>
    congrFun (norm_eq_zero.mp h) j))

theorem chart_exists [NeZero n] (W : Bounds n 1 M ρ) (hA : Good 1 M ρ A) :
    Nonempty (Chart A (invCost n * W.maxSize)) := by
  obtain ⟨S,u,hi,hS,hS',hu⟩ := exact_diagonal W hA
  let r : Fin n → ℂ := fun i => ‖S i‖
  let D := Matrix.diagonal (fun i => (r i)⁻¹)
  let T := Matrix.diagonal r
  have he : D*T = 1 := by
    rw [show D*T = Matrix.diagonal (fun i => (r i)⁻¹ * r i) from
      Matrix.diagonal_mul_diagonal _ _]
    have hh : (fun i => (r i)⁻¹ * r i) = (fun _ => (1:ℂ)) :=
      funext fun i => inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (row_nonzero hi i))
    rw [hh,Matrix.diagonal_one]
  have hb : D * S * (S⁻¹ * T) = 1 := by
    rw [← mul_assoc,mul_assoc D S,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi),mul_one,he]
  refine ⟨⟨D*S,u,?_,Matrix.det_ne_zero_of_right_inverse hb,?_,?_⟩⟩
  · intro i
    have h : (D*S) i = (r i)⁻¹ • S i := funext fun j => Matrix.diagonal_mul _ _ _ _
    rw [h,norm_smul,norm_inv,show ‖r i‖ = ‖S i‖ from Complex.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (row_nonzero hi i)]
  · have hT : ‖T‖ ≤ W.maxSize := by
      rw [show T = Matrix.diagonal r from rfl, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg W.size_pos.le).mpr
      intro i
      rw [show ‖r i‖ = ‖S i‖ from Complex.norm_of_nonneg (norm_nonneg _)]
      exact (pi_norm_le_iff_of_nonneg W.size_pos.le).mpr fun j => (entry_le S i j).trans hS
    rw [Matrix.inv_eq_right_inv hb]
    exact (norm_mul_le _ _).trans (mul_le_mul hS' hT (norm_nonneg _) (invCost_pos _).le)
  · have hc : Matrix.diagonal u * D = D * Matrix.diagonal u := by
      unfold D
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    rw [← mul_assoc,hc,mul_assoc,hu,mul_assoc]

namespace Chart
variable (F : Chart A K)

theorem transform : F.S * A * F.S⁻¹ = Matrix.diagonal F.u := by
  rw [← F.diag,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr F.inverse),mul_one]

theorem lab : labels A F.u := by
  rw [labels,← similarity_roots _ F.inverse,F.transform]
  exact labels_diagonal _

end Chart
end Simple
end Crossing
