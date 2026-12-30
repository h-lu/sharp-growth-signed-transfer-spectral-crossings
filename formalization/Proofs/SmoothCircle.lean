module

public import Proofs.CircleRoots

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
open Metric circleIntegral
variable {r : ℝ} {c : ℂ}

abbrev loop (n : ℕ) (c : ℂ) (r : ℝ) := C(↥(sphere c r), Mat n)
open scoped Classical

def onCircle (f : loop n c r) (u : ℂ) := if h : u ∈ sphere c r then f ⟨u,h⟩ else 0

theorem loop_integrable (hr : 0 < r) (f : loop n c r) :
    CircleIntegrable (onCircle f) c r := by
  apply ContinuousOn.circleIntegrable hr.le
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert f.continuous using 1
  funext u
  exact dite_eq_left u.property

def contour (n : ℕ) (c : ℂ) (r : ℝ) (hr : 0 < r) : loop n c r →L[ℝ] Mat n :=
  LinearMap.mkContinuous
    (E := loop n c r) (F := Mat n)
    { toFun := fun f => ∮ u in C(c,r), onCircle f u
      map_add' := by
        intro f g
        rw [← integral_add (loop_integrable hr f) (loop_integrable hr g)]
        apply integral_congr hr.le
        intro u hu
        simp only [onCircle,dite_eq_left hu, ContinuousMap.add_apply]
      map_smul' := by
        intro a f
        simp only [RingHom.id_apply,← circleIntegral.integral_smul]
        apply integral_congr hr.le
        intro u hu
        simp only [onCircle,dite_eq_left hu,ContinuousMap.smul_apply] }
    (2 * Real.pi * r) fun f =>
      norm_integral_le_of_norm_le_const hr.le fun u hu =>
        (show ‖onCircle f u‖ ≤ ‖f‖ by rw [onCircle,dite_eq_left hu];exact f.norm_coe_le_norm _)

def constLoop (n : ℕ) (c : ℂ) (r : ℝ) : Mat n →L[ℝ] loop n c r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Z => ContinuousMap.const _ Z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def shift (c : ℂ) (r : ℝ) (Z : Mat n) : loop n c r :=
  ⟨fun u => u.val • (1 : Mat n),continuous_subtype_val.smul continuous_const⟩ - constLoop n c r Z

theorem shift_ct (c : ℂ) (r : ℝ) : ContDiff ℝ 2 (shift (n := n) c r) :=
  contDiff_const.sub (constLoop n c r).contDiff

theorem shift_unit : IsUnit (shift c r Y) ↔ avoids Y c r := by
  rw [ContinuousMap.isUnit_iff_forall_isUnit]
  constructor
  · intro h u hu hm
    rw [mem_roots_iff,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one] at hm
    exact hm (h ⟨u,hu⟩)
  exact fun h u => good (h _ u.property)

theorem loop_inverse (h : IsUnit (shift c r Y)) (hr : 0 < r) :
    contour n c r hr (Ring.inverse (shift c r Y)) =
    ∮ u in C(c,r), resolvent Y u := by
  change (∮ u in C(c,r), onCircle _ u) = _
  apply integral_congr hr.le
  intro u hu
  rw [onCircle,dite_eq_left hu,resolvent]
  symm
  exact Matrix.inv_eq_right_inv (congrArg (fun f : loop n c r => f ⟨u,hu⟩)
    (Ring.mul_inverse_cancel _ h))

theorem circle_ct (hr : 0 < r) (ha : avoids Y c r) :
    ContDiffAt ℝ 2 (fun Z => projector Z (ball c r)) Y := by
  have h := shift_unit.mpr ha
  have hi : ContDiffAt ℝ 2 Ring.inverse (shift c r Y) :=
    contDiffAt_ringInverse ℝ h.unit
  have hc := shift_ct (n := n) c r
  have hs := (contour n c r hr).contDiff.contDiffAt.comp Y
    (hi.comp Y hc.contDiffAt)
  refine (contDiffAt_const (c := (2 * Real.pi * Complex.I : ℂ)⁻¹) |>.smul hs).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt.eventually (Units.isOpen.eventually_mem h)] with Z hZ
  change IsUnit (shift c r Z) at hZ
  rw [← riesz_eq hr (shift_unit.mp hZ),riesz,← loop_inverse hZ hr]
  rfl

end Spectral
end Crossing

