module

public import Proofs.TwoSided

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

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

def vectorCost (n : ℕ) (F H K : ℝ) :=
  frameSize F ^ 2 * (2*|H| + 2*transportCost n K)

omit h in
theorem vectorCost_bound (n : ℕ) (F H : ℝ) (hk : 0 < K) :
    frameSize F ^ 2 * transportCost n K ≤ vectorCost n F H K := by
  unfold vectorCost
  exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg H,transportCost_pos n hk]) (sq_nonneg _)

omit h in
theorem vectorCost_pos (n : ℕ) (F H : ℝ) (hk : 0 < K) :
    0 < vectorCost n F H K :=
  (mul_pos (pow_pos (one_pos.trans_le (frameSize_one _)) _) (transportCost_pos _ hk)).trans_le
    (vectorCost_bound n F H hk)

theorem Ydet (hr : T.rowIdentity) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    (T.Y x).det ≠ 0 := by
  change (T.P x * T.H x * T.R).det ≠ 0
  rw [Matrix.mul_assoc]
  exact det_prod (h.frame.det hx) (h.rowDet hr hs hx)

theorem recover_vectors (he : 0 < T.ε) (hr : T.rowIdentity) (hs : H₀*T.ε ≤ 1/2)
    (hK : 0 < K) (hh : T.controlled o W K) (hx : x ∈ Icc T.c T.b)
    (hc : vectorCost n F H₀ K ≤ C) :
    recoveryAt (T.Ux x) (T.Y x) T.ε C (T.Q o W x) ∧
    (T.correctedY x).det ≠ 0 ∧ twoSided (T.Ux x * (T.correctedY x)⁻¹) (C*T.Q o W x) := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have hq := h.Qpos o W hx
  have hi := h.rowDet hr hs hx
  have hu : T.Ux x = T.B x * T.transported x * T.rowImage x := by
    rw [hr.2 x hx,transported,rowImage,Matrix.mul_assoc _ (T.H x)]
  have hm := h.transport_est he hs hK hh hx
  have hz (D : Mat n) :
      T.Ux x * (D * T.rowImage x)⁻¹ = T.B x * T.transported x * D⁻¹ := by
    rw [hu, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _
      (isUnit_iff_ne_zero.mpr hi)]
  have hy : T.Y x = T.P x * T.rowImage x := Matrix.mul_assoc .. 
  have hf : T.correctedY x = T.B x * T.rowImage x := Matrix.mul_assoc ..
  constructor
  · apply recoveryAt_of_twoSided he hq.le ((vectorCost_pos n F H₀ hK).trans_le hc).le
      (h.invertUx ⟨h.sep.ac.trans hx.1,hx.2⟩) (h.Ydet hr hs hx)
    rw [hy,hz,B,Matrix.mul_assoc (T.P x)]
    have hk := (norm_nonneg _).trans (h.Kbound hx)
    have hc' : 0 ≤ H₀ := nonneg_of_mul_nonneg_left hk he
    have ht := (twoSided.small (h.Kbound hx) hs).mul hm
    have hp : F ≤ frameSize F := by unfold frameSize;linarith [le_abs_self F,abs_nonneg F]
    apply (ht.similar (h.frame.det hx) ((h.frame.norm hx).trans hp)
      ((h.frame.invNorm hx).trans hp)).mono
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (add_pos he hq).le)
    rw [vectorCost,abs_of_nonneg hc',mul_assoc (frameSize F ^ 2),
      ← mul_assoc (2 : ℝ) H₀]
    exact mul_le_mul_of_nonneg_left (correction_budget (by positivity) (transportCost_pos _ hK).le
      he hq.le (by linarith)) (sq_nonneg _)
  rw [hf,hz]
  refine ⟨det_prod (h.invertB hs hx) hi,?_⟩
  apply (hm.similar (h.invertB hs hx) (h.B_bound hs hx).1 (h.B_bound hs hx).2).mono
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((vectorCost_bound _ _ _ hK).trans hc) hq.le

end Terminal.data
end Crossing

