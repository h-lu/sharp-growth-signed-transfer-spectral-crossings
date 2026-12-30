module

public import Proofs.FiniteMaximum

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

theorem Groups.dilate_comm (hd : G.diag Z = Z) (w : ℕ → ℝ) :
    G.dilate w * Z = Z * G.dilate w := by
  ext i j
  rw [dilate,diagonal_mul,mul_diagonal]
  by_cases h : G.group i = G.group j
  · rw [h,mul_comm]
  rw [Groups.diag_iff.mp hd _ _ h,zero_mul,mul_zero]

namespace Terminal

def transportR (T : Terminal n) (x : ℝ) := (T.liftMat x)⁻¹ * T.R

namespace data
variable (h : T.data M L g F H₀)
include h

theorem liftDet (x : ℝ) : (T.liftMat x).det ≠ 0 :=
  Groups.dilate_det h.sep.groups (fun i _ => T.lift_pos x i)

theorem transportR_det (hr : T.rowIdentity) (ht : H₀*T.ε ≤ 1/2) (x : ℝ) :
    (T.transportR x).det ≠ 0 :=
  det_prod (det_inv (h.liftDet _)) (h.Rdet hr ht)

theorem balanced_image (hx : x ∈ Icc T.c T.b) :
    T.balanced x * T.transportR x = T.rowImage x := by
  rw [transportR,balanced,show T.liftMat x * T.H x = T.H x * T.liftMat x from
    Groups.dilate_comm (h.Hdiag hx) _,←Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _
      (isUnit_iff_ne_zero.mpr (h.liftDet _))]
  rfl

theorem measured_level (he : 0 < T.ε) (v : Vec n) (x : ℝ) (i : ℕ) :
    logWeight T.ε ‖act (rows T.R (T.G.part i)) v‖ -
      ((∫ t in x..T.b,T.ν i t) : ℝ) = logWeight T.ε ‖act (rows (T.transportR x) (T.G.part i)) v‖ := by
  rw [transportR,liftMat,Groups.dilate_inv h.sep.groups (fun i _ => T.lift_pos x i),
    Groups.rows_dilate,smul_act,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (T.lift_pos _ _).le),
    liftRate,← exp_neg, logWeight_offset he]
  rfl

theorem max_law (he : positiveTime T.ε) (ht : H₀*T.ε ≤ 1/2) (hri : T.rowIdentity)
    (hk : 0 < K) (hm : 0 < μ) (hr : T.recovery W K μ s)
    (hp : p ∈ Icc T.c T.b) (hq : T.Q o W p ≤ s) (hx : x ∈ Icc p T.b)
    (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε))
    (hC : (n+1 : ℝ) + (rowCost F K s + groupCost n D) ≤ C) {v : Vec n} (hv : v ≠ 0) :
    finiteError (T.maxPrediction v x) (level T.A T.ε T.a v x) (C*T.ε) := by
  have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
  have hd := h.transportR_det hri ht x
  have ha := h.rowBound he hk hm hr hp hq hx
  have hb := h.balance_bound he.1 hs hx' hu
  have hc := boundedLeft.intro (h.balanceDet hx') hb.1 hb.2 (T.transportR x)
  rw [h.balanced_image hx'] at hc
  have hh := (ha.trans hc).log_action hd hv
  simp only [maxPrediction,h.measured_level he.1]
  apply (finite_rows h.sep.groups he.1 hd hv).change (b := (rowCost F K s + groupCost n D)*T.ε)
  · change |T.ε * log ‖act (T.Ux x) v‖ - _| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos he.1,mul_comm _ T.ε]
    exact mul_le_mul_of_nonneg_left hh he.1.le
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hC he.1.le

end data
end Terminal
end Crossing

