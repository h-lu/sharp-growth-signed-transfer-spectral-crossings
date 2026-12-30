module

public import Proofs.PhaseTransport
public import Proofs.MaximumLaw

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

variable {X Y : Mat n} {q : ℝ}

theorem twoSided.compose (hxy : twoSided (X * Y⁻¹) a) (hyz : twoSided (Y * Z⁻¹) b)
    (hy : Y.det ≠ 0) : twoSided (X * Z⁻¹) (a+b+a*b) := by
  have h := hxy.mul hyz
  rwa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hy)] at h

theorem twoSided.from_small [NeZero n] (h : ‖Z-1‖ ≤ a) (ha : a ≤ 1/2) :
    twoSided Z (2*a) := by simpa only [add_sub_cancel] using twoSided.small h ha

theorem correction_right (he : 0 < ε) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : b*ε ≤ 1) :
    a*(ε+q)+b*ε+a*(ε+q)*(b*ε) ≤ (2*a+b)*(ε+q) := by
  linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg ha (add_nonneg he.le hq)),mul_nonneg hb hq]

namespace Terminal.data

def phaseAmplify (n : ℕ) (M L F H δ D : ℝ) := F^2 * (2 * phaseErr n M L F H δ D)

theorem phaseAmplify_nn (n : ℕ) (M L F H D : ℝ) (hd : 0 < δ) :
    0 ≤ phaseAmplify n M L F H δ D := by
  have := phaseErr_nn n M L F H D hd
  unfold phaseAmplify
  positivity

variable (h : T.data M L g F H₀)
include h

theorem phaseY_det (hr : T.rowIdentity) (ht : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    (T.phaseY x).det ≠ 0 :=
  det_prod (det_prod (h.frame.det hx) (T.phase_det x)) (h.Rdet hr ht)

theorem phase_ratio (hr : T.rowIdentity) (ht : H₀*T.ε ≤ 1/2) (_hx : x ∈ Icc T.c T.b) :
    T.Y x * (T.phaseY x)⁻¹ = T.P x * (T.H x * (T.phase x)⁻¹) * (T.P x)⁻¹ := by
  change T.P x * T.H x * T.R * (T.P x * T.phase x * T.R)⁻¹ = _
  rw [Matrix.mul_inv_rev,← Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _
    (isUnit_iff_ne_zero.mpr (h.Rdet hr ht)), Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem phase_recovery (he : positiveTime T.ε) (ht : H₀*T.ε ≤ 1/2) (hr : T.rowIdentity)
    (hk : 0 < K) (hw : T.recovery W K μ s) (hx : x ∈ Icc T.c T.b) (ha : T.pass o W s)
    (hs : simplePairs T.G T.A T.c T.b M₂ δ) (hp : eigenFrame T.G T.A T.P T.c T.b F)
    (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε))
    (h₁ : phaseErr n M L F H₀ δ D*T.ε ≤ 1/2) (h₂ : phaseAmplify n M L F H₀ δ D*T.ε ≤ 1/2)
    (hc : 2*K + phaseAmplify n M L F H₀ δ D ≤ C) :
    recoveryAt (T.Ux x) (T.phaseY x) T.ε C (T.Q o W x) := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have hd := phaseAmplify_nn n M L F H₀ D hs.1
  have hq := h.Qpos o W hx
  have hh := (twoSided.from_small (h.phase_error hs hp he hx hu) h₁).similar
    (h.frame.det hx) (h.frame.norm hx) (h.frame.invNorm hx)
  rw [← h.phase_ratio hr ht hx,← mul_assoc (2:ℝ),← mul_assoc (F^2)] at hh
  have hf := ((hw.2 o).2.1 ha x hx).1
  apply recoveryAt_of_twoSided he.1 hq.le (by linarith)
    (h.invertUx ⟨h.sep.ac.trans hx.1,hx.2⟩) (h.phaseY_det hr ht hx)
  apply (hf.2.1.compose hh hf.1).mono
  exact (correction_right he.1 hq.le hk.le hd (h₂.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_right hc (add_pos he.1 hq).le)

end Terminal.data
end Crossing

