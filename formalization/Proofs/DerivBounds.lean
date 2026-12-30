module

public import Proofs.PairSpectrum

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

theorem lip_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {v : E}
    (hcb : c < b) (hx : x ∈ Icc c b) (hd : HasDerivWithinAt f v (Icc c b) x)
    (hl : ∀ y ∈ Icc c b, ‖f y - f x‖ ≤ K * |y-x|) : ‖v‖ ≤ K := by
  have := accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc hcb x hx).accPt
  apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd).norm
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show y ≠ x from hy.2))
  change ‖(y-x)⁻¹ • (f y - f x)‖ ≤ K
  rw [norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_eq_div,div_le_iff₀ hp]
  exact hl y hy.1

theorem deriv_of_entries (h : ∀ i j, HasDerivWithinAt (fun t => A t i j) (Z i j) (Icc c b) x) :
    HasDerivWithinAt A Z (Icc c b) x := by
  let W := (ofEntries (Fin n) (Fin n)).restrictScalars ℝ
  have hd : HasDerivWithinAt (fun t i j => A t i j) (fun i j => Z i j) (Icc c b) x :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (h i)
  exact W.hasFDerivAt.comp_hasDerivWithinAt x hd

theorem entry_deriv (h : HasDerivWithinAt A Z (Icc c b) x) (i j : Fin n) :
    HasDerivWithinAt (fun t => A t i j) (Z i j) (Icc c b) x :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x h

theorem regular.deriv_bound (ha : regular 1 M c b A) (hcb : c < b)
    (hd : DifferentiableOn ℝ A (Icc c b)) (hx : x ∈ Icc c b) :
    HasDerivWithinAt A (diffAt A c b x) (Icc c b) x ∧ ‖diffAt A c b x‖ ≤ M :=
  ⟨(hd x hx).hasDerivWithinAt,lip_deriv hcb hx (hd x hx).hasDerivWithinAt fun _ hy => ha.lip hy hx⟩

theorem spectralFrame.diffInv (h : spectralFrame G A P c b F) :
    DifferentiableOn ℝ (fun t => (P t)⁻¹) (Icc c b) := by
  intro t ht
  have hh := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.det ht))
  have hi : DifferentiableAt ℝ Ring.inverse (P t) :=
    (contDiffAt_ringInverse (n := 1) ℝ hh.unit).differentiableAt one_ne_zero
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact hi.comp_differentiableWithinAt t (h.1.differentiableOn one_ne_zero t ht)

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem lambda_diff : DifferentiableOn ℝ T.Λ (Icc T.c T.b) :=
  (h.frame.diffInv.mul (h.sep.smooth.differentiableOn one_ne_zero)).mul
    (h.frame.1.differentiableOn one_ne_zero)

theorem Ddiff (hp : eigenFrame T.G T.A T.P T.c T.b F) :
    DifferentiableOn ℝ T.D (Icc T.c T.b) :=
  h.frame.diffInv.mul ((Spectral.der_cont_two h.sep.cb hp.2.1).differentiableOn one_ne_zero)

def dBound (F : ℝ) := 2*(|F| + |F|^3)*|F|

theorem Dreg (hp : eigenFrame T.G T.A T.P T.c T.b F) :
    regular 1 (dBound F) T.c T.b T.D := by
  have hf := h.frame.fl h.sep.cb.le
  have hh : regular 1 F T.c T.b (derivWithin T.P (Icc T.c T.b)) := by
    apply regular_diff (Spectral.der_cont_two h.sep.cb hp.2.1) (fun _ hx => h.frame.deriv hx)
    intro y hy
    have hu := (hp.2.2 _ hy).1
    rwa [show (2:ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one] at hu
  rw [dBound,abs_of_nonneg hf]
  exact (h.frame.reg.inverse (fun _ hx => h.frame.det hx) (fun _ hx => h.frame.invNorm hx)
    hf).product hh (by positivity) hf

end Terminal.data
end Crossing

