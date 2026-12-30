module

public import Proofs.SpinMatrix
public import Proofs.SmoothBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

def repeated {m : ℕ} : Vec m →L[ℝ] Mat m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => Matrix.of fun i _ => y i
    map_add' := by intro y z;ext; simp
    map_smul' := by intro a y; ext; simp }

theorem act_classical {m : ℕ} [NeZero m] {A : Path m} {ε : ℝ} {v : ℝ → Vec m}
    (hc : Continuous A) (h : ∀ t, HasDerivAt v (ε⁻¹ • act (A t) (v t)) t) (x a : ℝ) :
    act (U A ε x a) (v a) = v x := by
  have he (Q : Mat m) (y : Vec m) : repeated (act Q y) = Q * repeated y := rfl
  have hd (t) : HasDerivAt (fun t => repeated (v t)) (ε⁻¹ • (A t * repeated (v t))) t := by
    rw [← he,← map_smul]
    exact repeated.hasFDerivAt.comp_hasDerivAt t (h t)
  have hh := U_classical hc hd x a
  exact PiLp.ext fun i => congrArg (fun B : Mat m => B i 0) hh

theorem act_eigen_flow {m : ℕ} [NeZero m] {B : Mat m} {v : Vec m} {d : ℝ}
    (hv : act B v = d • v) (ε x : ℝ) :
    act (U (fun _ => B) ε x 0) v = Real.exp (d*x/ε) • v := by
  let f := fun t => d*t/ε
  have hd (t) : HasDerivAt f (d/ε) t := by
    simpa using (((hasDerivAt_id' t).const_mul d).div_const ε)
  let y := fun t => Real.exp (f t) • v
  have hy (t) : HasDerivAt y (ε⁻¹ • act B (y t)) t := by
    unfold y
    rw [act_real_smul,hv,smul_smul,smul_smul,show ε⁻¹ * Real.exp (f t)*d =
      Real.exp (f t)*(d/ε) by ring]
    exact (hd t).exp.smul_const _
  simpa [y,f] using act_classical (A := fun _ => B) continuous_const hy x 0

namespace Spin
open Real Matrix
variable {ε d s x t : ℝ}

theorem field_inter (ε d x : ℝ) :
    U (field ε d) ε x 0 = R (x/ε) * U (fun _ => d • D) ε x 0 := by
  let V := fun t => ε⁻¹ • (J * R (t/ε))
  have hq (t) : HasDerivAt (fun t => R (t/ε)) (V t) t := by
    have ht : HasDerivAt (fun t => t/ε) ε⁻¹ t := by simpa using (hasDerivAt_id' t).div_const ε
    exact (deriv_R _).scomp t ht
  have hr (t) : ε⁻¹ • (field ε d t * R (t/ε)) = V t + ε⁻¹ • (R (t/ε) * d • D) := by
    unfold field V
    rw [conjugated,mul_assoc,R_mul',mul_one,mul_add,R_comm,smul_add]
  simpa using U_intertwine (field_cont ε d) continuous_const hq hr x 0

theorem field_level (he : 0 < ε) (d : ℝ) :
    level (field ε d) ε 0 (coord 2 0) 1 = d := by
  have hv : act (d • D) (coord 2 0) = d • coord 2 0 := by
    rw [smul_act]
    congr 1
    ext i : 1
    change ∑ j, D i j * coord 2 0 j = _
    fin_cases i <;> simp [D,coord]
  unfold level radius
  rw [field_inter,act_mul,act_eigen_flow hv,act_real_smul,norm_smul,
    R_coord_norm,Real.norm_of_nonneg (exp_pos _).le,mul_one,log_exp]
  field_simp

theorem field_reg (hs : s ∈ Ioc (0:ℝ) 2) :
    ∃ M > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) 1, regular s M 0 1 (field ε (ε^s)) := by
  have hr : ContDiff ℝ 2 rotating := by simpa using rotating_smooth 2
  obtain ⟨C,hC,h⟩ := Smooth.periodic_regular (by positivity) rotating_per hr hs
  obtain ⟨L,hL,hl⟩ := Smooth.fixed_regular (F := fun _ => J) contDiff_const zero_lt_one hs
  refine ⟨L+C,by positivity,?_⟩
  intro ε he
  have heq : field ε (ε^s) = (fun _ => J) + Smooth.rescale ε s 0 rotating := by
    funext t;simp [field,Smooth.rescale]
  rw [heq]
  exact hl.add (h _ he _ _ _ zero_lt_one) zero_lt_one

end Spin
end Crossing
