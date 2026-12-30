module

public import Proofs.LeftFactor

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

namespace Terminal.data
def rowCost (F K s : ℝ) := 1 + K*(1+K*s) + |F|
def groupCost (n : ℕ) (D : ℝ) := matrixCost n * exp D

theorem rowCost_pos (F : ℝ) (hk : 0 < K) (hs : 0 < s) : 0 < rowCost F K s := by
  unfold rowCost
  positivity

theorem groupCost_pos (n : ℕ) (D : ℝ) : 0 < groupCost n D := mul_pos (matrixCost_pos _) (exp_pos _)

variable (h : T.data M L g F H₀)
include h

theorem rowBound (he : positiveTime T.ε) (hk : 0 < K) (hm : 0 < μ) (hr : T.recovery W K μ s)
    (hp : p ∈ Icc T.c T.b) (hq : T.Q o W p ≤ s) (hx : x ∈ Icc p T.b) :
    boundedLeft (T.Ux x) (T.rowImage x) (rowCost F K s) := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have ha := hr.2 o
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  have hh := (ha.2.1 (.inr ⟨p,hp,hq⟩) _ hx').1
  have hu := h.invertUx ⟨h.sep.ac.trans hx'.1,hx'.2⟩
  have hl := hh.2.1.boundedLeft hu hh.1
  have hc : T.Q o W x ≤ K*s := (h.Q_after he.1 hk hm ha.1 hp hx).trans
    (mul_le_mul_of_nonneg_left hq hk.le)
  have hy : T.Y x = T.P x * T.rowImage x := Matrix.mul_assoc ..
  rw [hy] at hl
  refine (hl.trans (boundedLeft.intro (h.frame.det hx')
    ((h.frame.norm hx').trans (le_abs_self _))
    ((h.frame.invNorm hx').trans (le_abs_self _)) _)).mono ?_
  unfold rowCost
  have := he.2.le
  gcongr

theorem final_row : T.rowImage T.b = T.R := by
  rw [rowImage,H,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (h.Vdet (right_mem_Icc.mpr h.sep.cb.le))),Matrix.one_mul]

theorem Rdet (hr : T.rowIdentity) (ht : H₀*T.ε ≤ 1/2) : T.R.det ≠ 0 := by
  rw [← h.final_row]
  exact h.rowDet hr ht (right_mem_Icc.mpr h.sep.cb.le)

theorem balanced_left (he : 0 < T.ε) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hx : x ∈ Icc T.c T.b) (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε)) :
    boundedLeft (T.balanced x * T.R) T.R (groupCost n D) :=
  boundedLeft.intro (h.balanceDet hx) (h.balance_bound he hs hx hu).1
    (h.balance_bound he hs hx hu).2 _

theorem partial_growth (he : positiveTime T.ε) (ht : H₀*T.ε ≤ 1/2) (hri : T.rowIdentity)
    (hk : 0 < K) (hm : 0 < μ) (hc : 0 < s) (hr : T.recovery W K μ s)
    (hp : p ∈ Icc T.c T.b) (hq : T.Q o W p ≤ s) (hx : x ∈ Icc p T.b)
    (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε))
    (hC : n * (2*rowCost F K s + groupCost n D) ≤ C) (hj : k ≤ n) :
    |growth T.A T.ε k x T.a - (growth T.A T.ε k T.b T.a - S T.A k T.b x)| ≤ C*T.ε := by
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  have ha := (h.rowBound he hk hm hr hp hq hx).log_volume (h.rowDet hri ht hx') hj
  have hb := (h.rowBound he hk hm hr hp hq (right_mem_Icc.mpr hp.2)).log_volume
    (h.rowDet hri ht (right_mem_Icc.mpr h.sep.cb.le)) hj
  rw [h.final_row] at hb
  have hd := (h.balanced_left he.1 hs hx' hu).log_volume (h.Rdet hri ht) hj
  have ho := ((hr.2 o).2.2 p hp hq x hx).2
  rw [h.lift_volume he.1 ht hri hs hx' hj ho,log_mul (exp_pos _).ne'
    (vol_pos (h.rowDet hri ht hx') hj).ne',log_exp] at hd
  change |T.ε*log (vol k (T.Ux x)) - (T.ε*log (vol k (T.Ux T.b)) - S T.A k T.b x)| ≤ _
  have hl : (k : ℝ) * (2*rowCost F K s + groupCost n D) ≤ C :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
      (by have := rowCost_pos F hk hc;have := groupCost_pos n D;positivity)).trans hC
  have hh : |log (vol k (T.Ux x)) - (log (vol k (T.Ux T.b)) - S T.A k T.b x/T.ε)| ≤ C := by
    rw [abs_le] at *
    constructor <;> linarith
  have hw := mul_le_mul_of_nonneg_left hh he.1.le
  rw [← abs_of_pos he.1, ← abs_mul,abs_of_pos he.1] at hw
  simpa only [mul_sub,mul_div_cancel₀ _ he.1.ne',mul_comm T.ε C] using hw

end Terminal.data
end Crossing

