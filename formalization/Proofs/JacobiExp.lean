module

public import Proofs.JacobiPower

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Jacobi
variable {J : RMat n} {I H : Index n j} {p q : Fin j}

theorem solve {W : ℝ → Compound n j} (Q : Compound n j)
    (hw : W 0 = 1) (hd : ∀ t, HasDerivAt W (Q * W t) t) (t : ℝ) :
    W t = NormedSpace.exp (t • Q) := by
  let E := fun x : ℝ => NormedSpace.exp (x • Q)
  let F := fun x : ℝ => E (-x) * W x
  have h (x : ℝ) : HasDerivAt F 0 x := by
    have he : HasDerivAt (fun y => E (-y)) (-(E (-x) * Q)) x := by
      simpa only [neg_smul,one_smul,Function.comp_def,E] using (hasDerivAt_exp_smul_const Q (-x)).scomp x (hasDerivAt_id' x).neg
    convert he.mul (hd x) using 1
    rw [neg_mul,mul_assoc,neg_add_cancel]
  have hz := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
  have hc : E t * E (-t) = 1 := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (Compound n j)
    rw [show E t * E (-t) = NormedSpace.exp (t • Q + (-t) • Q) from
      (NormedSpace.exp_add_of_commute (((Commute.refl Q).smul_left t).smul_right (-t))).symm,
      ← add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]
  have hz' : E (-t) * W t = 1 := by
    rw [show E (-t) * W t = F 0 from hz]
    simp [F,E,hw]
  calc W t = E t * (E (-t) * W t) := by rw [← mul_assoc,hc,one_mul]
       _ = _ := by rw [hz',mul_one]

theorem shifted_wedge (J : RMat n) (j : ℕ) (t : ℝ) :
    exp (t * ‖additive j (cx J)‖) • wedge j (NormedSpace.exp (t • cx J)) =
      NormedSpace.exp (t • adj J j) := by
  let c := ‖additive j (cx J)‖
  let W := fun t : ℝ => exp (t*c) • wedge j (NormedSpace.exp (t • cx J))
  refine solve (W := W) _ (by simp [W,wedge_one]) ?_ t
  intro x
  have he : HasDerivAt (fun t : ℝ => exp (t*c)) (exp (x*c)*c) x := by
    simpa using ((hasDerivAt_id' x).mul_const c).exp
  have hm := he.smul (wedge_left_deriv (hasDerivAt_exp_smul_const' (cx J) x) j)
  convert hm using 1
  simp only [W,adj,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,smul_add,smul_smul,c]

theorem strict_minor (hj : tridiagonal J) (hn : j ≤ n) (I H : Index n j)
    (ht : 0 < t) : 0 < (wedge j (NormedSpace.exp (t • cx J)) I H).re := by
  open scoped ComplexOrder in
    have h := (Complex.pos_iff.mp (exp_positive hj hn I H ht)).1
    rw [← shifted_wedge,Matrix.smul_apply,Complex.smul_re,smul_eq_mul] at h
    exact pos_of_mul_pos_right h (exp_pos _).le

end Jacobi
end Crossing
