module

public import Proofs.ExtendedData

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
variable {M₁ : ℝ}

theorem twoSided.reverse {X Y : Mat n} (h : twoSided (X*Y⁻¹) C) (hx : X.det ≠ 0)
    (hy : Y.det ≠ 0) : twoSided (Y*X⁻¹) C := by
  have hh := h.2
  rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)] at hh
  exact ⟨hh,by rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx)]
               exact h.1⟩

theorem twoSided.merge {X Y : Mat n} (ht : tiny ε ≤ 1/2) (hε : tiny ε ≤ ε)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (ha : ‖Y*X⁻¹-1‖ ≤ tiny ε)
    (hb : twoSided (Y*Z⁻¹) (D*ε)) [NeZero n] : twoSided (X*Z⁻¹) ((2+2*D)*ε) := by
  have hh := ((twoSided.from_small ha ht).reverse hy hx).compose hb hy
  have hn := (norm_nonneg _).trans hb.1
  exact hh.mono (by linarith [mul_le_mul_of_nonneg_right ht hn])

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem expanded_cap (he : 0 < T.ε) (ht : tiny T.ε ≤ 1/2) (hh : T.inputApprox Z W C) :
    (T.expanded Z).majorizes (T.enlarged W) := by
  have hz : ‖T.multiplier Z - 1‖ ≤ 1/2 := (show ‖T.multiplier Z - 1‖ ≤ tiny T.ε from
    hh.2.1).trans ht
  intro i hi
  change vol (T.G.q i) ((T.expanded Z).Ux T.c) ≤ T.enlarged W i
  rw [h.expanded_U he hz ⟨h.sep.ac,h.sep.cb.le⟩]
  exact hh.2.2.2.1 i hi

theorem expanded_pass (he : 0 < T.ε) (ht : tiny T.ε ≤ 1/2) (hh : T.inputApprox Z W C)
    (hc : C*tiny T.ε ≤ 1) (hp : p ∈ Icc T.c T.b) (hq : T.Q o W p ≤ C₀*T.ε) :
    (T.expanded Z).Q o (T.enlarged W) p ≤ 2 * |C₀| * T.ε := by
  have hz : ‖T.multiplier Z - 1‖ ≤ 1/2 := (show ‖T.multiplier Z - 1‖ ≤ tiny T.ε from hh.2.1).trans ht
  rw [h.expanded_Q he hz,mul_assoc]
  exact ((hh.2.2.2.2 o).2 p hp).trans (mul_le_mul
    (show 1+C*tiny T.ε ≤ 2 by linarith)
    (hq.trans (mul_le_mul_of_nonneg_right (le_abs_self _) he.le)) (h.Qpos o W hp).le (by norm_num))

theorem shifted_predict {Y Y' : Path n} (he : 0 < T.ε) (ht : tiny T.ε ≤ 1/2)
    (hε : tiny T.ε ≤ T.ε) (hh : T.inputApprox Z W C) (hp : p ∈ Icc T.c T.b)
    (hY : (T.expanded Z).predicts Y' p D) (hy : EqOn Y' Y (Icc T.c T.b)) :
    T.predicts Y p (2+2*D) := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε := hh.2.1
  intro x hx
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  have hx'' : x ∈ Icc T.a T.b := ⟨h.sep.ac.trans hx'.1,hx.2⟩
  have ha := hY x hx
  rw [hy hx', h.expanded_U he (hz.trans ht) hx''] at ha
  exact ⟨ha.1,twoSided.merge ht hε (h.invertUx hx'')
    (h.shifted_det (h.multiplier_det hz ht) hx'') (hh.2.2.1 x hx'') ha.2⟩

end Terminal.data
end Crossing

