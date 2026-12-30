module

public import Proofs.Projection
public import Proofs.Labels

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

def evalVec (v : Vec n) : Mat n →L[ℂ] Vec n :=
  LinearMap.toContinuousLinearMap ((LinearMap.applyₗ v) ∘ₗ (op n).toLinearMap)

theorem evalVec_eq (Y : Mat n) (v : Vec n) : evalVec v Y = act Y v := op_act Y v

def avoids (Y : Mat n) (c : ℂ) (r : ℝ) : Prop := ∀ u ∈ sphere c r, u ∉ roots Y

theorem good (hu : w ∉ roots Y) : IsUnit (w • (1 : Mat n) - Y) := by
  rwa [mem_roots_iff,spectrum.mem_iff, not_not,Algebra.algebraMap_eq_smul_one] at hu

theorem cont_res (ha : avoids Y c r) : ContinuousOn (resolvent Y) (sphere c r) := by
  intro u hu
  unfold resolvent
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have h := good (ha u hu)
  have hi : ContinuousAt Ring.inverse (u • (1 : Mat n)-Y) :=
    (contDiffAt_ringInverse (n := 1) ℝ h.unit).continuousAt
  exact (hi.comp (f := fun w : ℂ => w • (1 : Mat n)-Y)
    ((continuousAt_id.smul continuousAt_const).sub continuousAt_const)).continuousWithinAt

theorem step_res (hu : w ∉ roots Y) (hz : w ≠ z) (v : Vec n) :
    act (resolvent Y w) v =
    (w-z)⁻¹ • (v + act (resolvent Y w) (act (Y - z • 1) v)) := by
  have h : resolvent Y w * (w • 1 - Y) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (good hu))
  have he : w • (1 : Mat n) - Y = (w-z) • (1 : Mat n) - (Y-z • 1) := by
    rw [sub_smul]; abel
  rw [he, mul_sub, mul_smul_comm, mul_one, sub_eq_iff_eq_add] at h
  apply (eq_inv_smul_iff₀ (sub_ne_zero.mpr hz)).mpr
  rw [← act_smul,h, act_add, act_one, act_mul]

open scoped Classical

theorem pole (hr : 0 < r) (hz : z ∉ sphere c r) (k : ℕ) :
    (∮ w in C(c,r), ((w-z)^(k+1))⁻¹) =
      if k = 0 ∧ z ∈ ball c r then (2 * Real.pi * Complex.I : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [zero_add,pow_one, true_and]
    split
    · exact integral_sub_inv_of_mem_ball ‹_›
    next h =>
      have he : r < dist z c :=
        lt_of_le_of_ne (le_of_not_gt (mt mem_ball.mpr h)) (Ne.symm (mt mem_sphere.mpr hz))
      apply DiffContOnCl.circleIntegral_eq_zero hr.le
      apply DifferentiableOn.diffContOnCl
      refine (differentiableOn_id.sub (differentiableOn_const z)).inv ?_
      intro y hy
      exact sub_ne_zero.mpr fun h' =>
        he.not_ge (mem_closedBall.mp (closure_ball_subset_closedBall ((show y = z from h') ▸ hy)))
  rw [ite_eq_right (fun h => hk h.1)]
  simpa only [zpow_negSucc] using
    integral_sub_zpow_of_ne (n := Int.negSucc k) (by omega) c z r


theorem circle_res (hr : 0 < r) (ha : avoids Y c r) (hz : z ∈ roots Y)
    {d : ℕ} (hv : act ((Y-z • 1)^d) v = 0) (k : ℕ) :
    (∮ w in C(c,r), ((w-z)^k)⁻¹ • act (resolvent Y w) v) =
    (if k = 0 ∧ z ∈ ball c r then (2 * Real.pi * Complex.I : ℂ) else 0) • v := by
  induction d generalizing k v with
  | zero =>
    rw [pow_zero,act_one] at hv
    simp [hv,act_zero,circleIntegral]
  | succ d ih =>
    rw [pow_succ,act_mul] at hv
    let v' := act (Y-z • 1) v
    let f := fun w => ((w-z)^(k+1))⁻¹
    have hc : ContinuousOn f (sphere c r) :=
      ((continuousOn_id.sub continuousOn_const).pow _).inv₀ fun u hu =>
        pow_ne_zero _ (sub_ne_zero.mpr (fun e => ha u hu ((show u = z from e).symm ▸ hz)))
    have hc' : ContinuousOn (fun w => act (resolvent Y w) v') (sphere c r) := by
      simp only [← evalVec_eq]
      exact (evalVec v').continuous.comp_continuousOn (cont_res ha)
    trans ∮ w in C(c,r), f w • v + f w • act (resolvent Y w) v'
    · apply integral_congr hr.le
      intro w hw
      dsimp only [f,v']
      rw [step_res (ha w hw) (fun e => ha w hw (e.symm ▸ hz)),smul_smul,
        pow_succ, mul_inv,smul_add]
    rw [integral_add (f := fun w => f w • v) (g := fun w => f w • act (resolvent Y w) v') ((hc.smul continuousOn_const).circleIntegrable hr.le)
      ((hc.smul hc').circleIntegrable hr.le)]
    unfold f v'
    rw [circleIntegral.integral_smul_const, pole hr (fun h => ha z h hz),ih hv]
    simp

theorem circle_act {f : ℂ → Mat n} (h : CircleIntegrable f c r) (v : Vec n) :
    act (∮ u in C(c,r), f u) v = ∮ u in C(c,r), act (f u) v := by
  simp only [← evalVec_eq,circleIntegral, ← (evalVec v).intervalIntegral_comp_comm h.out,
    map_smul]

def riesz (c : ℂ) (r : ℝ) (Y : Mat n) :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ u in C(c,r), resolvent Y u

theorem riesz_eq (hr : 0 < r) (ha : avoids Y c r) :
    riesz c r Y = projector Y (ball c r) := by
  apply test Y
  intro z hz v hv
  rw [riesz,act_smul,circle_act ((cont_res ha).circleIntegrable hr.le),
    project _ hz hv]
  have he := circle_res hr ha hz (space_iff.mp hv) 0
  simp only [pow_zero,inv_one,one_smul,true_and] at he
  rw [he]
  split
  · rw [inv_smul_smul₀ (by simp [Real.pi_ne_zero,Complex.I_ne_zero])]
  · rw [zero_smul,smul_zero]

end Spectral
end Crossing

