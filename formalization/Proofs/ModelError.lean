module

public import Proofs.PassageEntry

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

theorem gaussian_zero (hc : 0 < c) (K : ℝ) :
    Tendsto (fun l : ℝ => K*exp (-c*l^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℝ => l^2) atTop atTop := tendsto_pow_atTop (by decide)
  simpa only [mul_zero,Function.comp_def] using
    (tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul K

namespace Passage

def trueLevel (P : Passage n k) (l : ℝ) (v : Vec n) := level (P.A (1/l)) (1/l) (-1) v
def modelLevel (P : Passage n k) (l : ℝ) (v : Vec n) (x : ℝ) :=
  (1/l) * log ‖act (P.model l x) v‖

theorem exact_det (P : Passage n k) (l x : ℝ) : (P.exact l x).det ≠ 0 :=
  Whole.det (P.cont_A _) _ _ _

namespace differentiableError
variable (h : P.differentiableError l x C c)
include h

theorem relative (hj : j ∈ Icc 1 n) (v : Exterior n j) :
    ‖act (wedge j (P.exact l x) - wedge j (P.model l x)) v‖ ≤
    C*exp (-c*l^2)*‖act (wedge j (P.exact l x)) v‖ := by
  simpa only [iteratedDeriv_zero,error] using (((h.2.2.2 j hj).2.2 0 (by decide)).2.2 v).1

theorem volume (hj : j ∈ Icc 1 n) (hr : 0 ≤ C) (he : 2*(C*exp (-c*l^2)) ≤ 1) :
    |log (vol j (P.model l x)) - log (vol j (P.exact l x))| ≤ 1 := by
  let r := C*exp (-c*l^2)
  have hx := vol_pos (P.exact_det l x) hj.2
  have hd : ‖wedge j (P.exact l x) - wedge j (P.model l x)‖ ≤ r * vol j (P.exact l x) := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by unfold r;positivity) hx.le)
    intro v
    rw [mul_assoc]
    exact (h.relative hj v).trans (mul_le_mul_of_nonneg_left (norm_act_le ..) (by positivity))
  have he' := mul_le_of_le_one_left hx.le he
  rw [mul_assoc] at he'
  have h' := (log_enclosure hx he' (u := vol j (P.model l x))
    ((abs_norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev]))).2
  exact h'.trans ((div_le_one hx).mpr he')

theorem vector (hn : 1 ≤ n) (hv : v ≠ 0) (he : 2*(C*exp (-c*l^2)) ≤ 1) :
    ‖unit (act (P.model l x) v) - unit (act (P.exact l x) v)‖ ≤ 2*(C*exp (-c*l^2)) ∧
    |log ‖act (P.model l x) v‖ - log ‖act (P.exact l x) v‖| ≤ 2*(C*exp (-c*l^2)) := by
  have hh := h.relative (j := 1) ⟨le_rfl,hn⟩ (liftOne v)
  rw [wedge_one_eq,wedge_one_eq,← map_sub,wedgeOne_act,act_sub,liftOne_norm,
    wedgeOne_act,liftOne_norm,norm_sub_rev] at hh
  exact (relative_geometry (Spectral.act_nonzero (P.exact_det l x) hv) he hh).2

theorem level (hn : 1 ≤ n) (hv : v ≠ 0) (he : 2*(C*exp (-c*l^2)) ≤ 1) (hl : 0 < l) :
    |P.modelLevel l v x - P.trueLevel l v x| ≤ (1/l)*(2*(C*exp (-c*l^2))) := by
  unfold modelLevel trueLevel Crossing.level
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/l)]
  exact mul_le_mul_of_nonneg_left (h.vector hn hv he).2 (by positivity)

end differentiableError
end Passage
end Crossing
