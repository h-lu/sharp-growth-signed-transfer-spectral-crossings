module

public import Proofs.Transport
public import Proofs.NearNormal

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

theorem adj_smooth (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℂ k (fun X : Mat n => X.adjugate) := by
  let f := fun X : Mat n => fun i j => X.adjugate i j
  suffices h : ContDiff ℂ k f from (ofEntries (Fin n) (Fin n)).contDiff.comp h
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    simp only [f,Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact contDiff_const.mul (det_smooth.comp (minorMap j.succAbove i.succAbove).contDiff)

theorem lipschitz_adj (n : ℕ) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ B Y : Mat n, ‖B‖ ≤ M → ‖Y‖ ≤ M →
      ‖B.adjugate - Y.adjugate‖ ≤ C * ‖B - Y‖ := by
  obtain ⟨L,hL⟩ := ((adj_smooth (k := 1) n).restrict_scalars ℝ).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : Mat n) M) (isCompact_closedBall _ _)
  refine ⟨L+1,by positivity,fun B Y hB hY => ?_⟩
  have hi := hL.dist_le_mul B (by simpa [Metric.mem_closedBall] using hB) Y
    (by simpa [Metric.mem_closedBall] using hY)
  rw [dist_eq_norm,dist_eq_norm] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem pencil_bound [NeZero n] {w : ℂ} (hB : ‖B‖ ≤ M) (hw : ‖w‖ ≤ K) :
    ‖pencil B w‖ ≤ K+M := by
  unfold pencil
  refine (norm_sub_le _ _).trans (add_le_add ?_ hB)
  rwa [norm_smul,norm_one,mul_one]

def SlotsControlled (n m : ℕ) (M ρ K : ℝ) : Prop :=
  ∀ B : Mat n, ‖B‖ ≤ M → diskCap m ρ B → ∀ η ∈ Ioc (0:ℝ) 1, ∀ D : Nodes B η,
    ∀ i, ∀ X Y : Mat n, ‖X‖ ≤ M+1 → ‖Y‖ ≤ M+1 →
      ‖slot B X η (D.points i) - slot B Y η (D.points i)‖ ≤
        K/η^(m-1) * ‖X-Y‖

theorem slots_controlled (n m : ℕ) [NeZero n] (M : ℝ) (hm : 1 ≤ m) (hr : 0 < ρ) :
    ∃ K > (0:ℝ), SlotsControlled n m M ρ K := by
  obtain ⟨C,hC,hL⟩ := lipschitz_adj n (M + spread n + (M+1))
  refine ⟨C/(min ρ 1)^n,by positivity,?_⟩
  intro B hB hc η hη D i X Y hX hY
  let w := D.points i
  have hw := D.node_bound hB hη.2 i
  have hl := hL _ _ (pencil_bound hX hw) (pencil_bound hY hw)
  have hp := hη.1
  have hd : (min ρ 1)^n * η^m ≤ ‖(pencil B w).det‖ :=
    determinant_lower hr hc hη.1 hη.2 (D.away i)
  have he : ‖adj X w - adj Y w‖ ≤ C * ‖X-Y‖ := by
    simpa only [adj,pencil,sub_sub_sub_cancel_left,norm_sub_rev Y X] using hl
  rw [slot,slot,← smul_sub,norm_smul,norm_div,Complex.norm_of_nonneg hp.le]
  apply (mul_le_mul (div_le_div_of_nonneg_left hp.le (by positivity) hd) he (norm_nonneg _)
    (by positivity)).trans_eq
  rw [show η^m = η^(m-1)*η by rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp

theorem stable_inverse {X : Mat n} (hB : B.det ≠ 0) (hK : ‖B⁻¹‖ ≤ K)
    (hc : K * ‖X-B‖ ≤ 1/2) :
    X.det ≠ 0 ∧ ‖X⁻¹‖ ≤ 2*K := by
  have hsmall : ‖B⁻¹ * (B-X)‖ ≤ 1/2 := (norm_mul_le B⁻¹ (B-X)).trans (by
    rw [norm_sub_rev B]
    exact (mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans hc)
  have hb := isUnit_iff_ne_zero.mpr hB
  have hu := ((Matrix.isUnit_iff_isUnit_det _).mpr hb).mul
    (isUnit_one_sub_of_norm_lt_one (hsmall.trans_lt (by norm_num)))
  rw [mul_sub,mul_one,← mul_assoc,Matrix.mul_nonsing_inv _ hb,one_mul,sub_sub_cancel] at hu
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨isUnit_iff_ne_zero.mp hd,?_⟩
  have hh : X⁻¹ = B⁻¹ + B⁻¹*(B-X)*X⁻¹ := by
    rw [mul_sub,Matrix.nonsing_inv_mul _ hb,sub_mul,one_mul,mul_assoc,Matrix.mul_nonsing_inv _
      hd,mul_one,add_sub_cancel]
  have h := norm_add_le B⁻¹ (B⁻¹*(B-X)*X⁻¹)
  rw [← hh] at h
  linarith [norm_mul_le (B⁻¹*(B-X)) X⁻¹, mul_le_mul_of_nonneg_right hsmall (norm_nonneg X⁻¹)]

end Adapt
end Crossing
