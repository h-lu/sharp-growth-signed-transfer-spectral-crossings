module

public import Proofs.RotationNorm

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

namespace Passage
variable {ω : ℝ}

def channel (P : Passage n k) (l x : ℝ) (i : ℕ) (v : Vec n) : ℝ :=
  ‖exp (l*P.action i x) • P.amplitude i v‖^2

theorem differentiableError.abs_matrix (h : P.differentiableError l x C c) :
    ‖P.exact l x - P.model l x‖ ≤ C*exp (-c*l^2) := by
  simpa only [iteratedDeriv_zero] using (h.2.2.1 0 (by omega)).1

theorem differentiableError.abs_vector (h : P.differentiableError l x C c)
    (hv : ‖v‖ = 1) : ‖act (P.exact l x) v - act (P.model l x) v‖ ≤ C*exp (-c*l^2) := by
  rw [← act_sub]
  exact (norm_act_le _ _).trans (by rw [hv,mul_one];exact h.abs_matrix)

theorem resonant_atTop (hw : 0 < ω) : Tendsto (resonant ω) atTop atTop := by
  have hp : 0 < 4*π/ω := by positivity
  have he : resonant ω = fun j : ℕ => 4*π/ω * (j:ℝ) := by funext;unfold resonant;ring
  rw [he]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop hp

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem model_part (hr : P.rotating ω) (hv : supported P.E v) (l x : ℝ) (i : ℕ) :
    ‖restrictVec (act (P.model l x) v) (P.G.part i)‖ =
      exp (l*P.action i x) * ‖P.amplitude i (P.turn v (-l*ω/2))‖ := by
  have hh : act (P.free (-l/2)) v = exp ((-l/2)*P.γ P.G.last) • P.turn v (-l*ω/2) := by
    rw [hp.factor,act_mul,act_scalarFlow (supported.act (hp.diagRot _) hv),
      hp.rotate_E hr hv,show -l/2*ω = -l*ω/2 by ring]
  rw [model,act_mul,act_mul,hp.part_norm hr.2.1,hh,← act_restrict,act_scale,
    norm_smul,Real.norm_of_nonneg (exp_pos _).le,← mul_assoc,← exp_add,
    show l*x^2/2*P.γ i+ -l/2*P.γ P.G.last = l*P.action i x by unfold action; ring]
  rfl

theorem model_sq (hr : P.rotating ω) (hv : supported P.E v) (l x : ℝ) :
    ‖act (P.model l x) v‖^2 =
      ∑ i ∈ Finset.range P.G.count, P.channel l x i (P.turn v (-l*ω/2)) := by
  rw [hp.groups.norm_by_groups]
  apply Finset.sum_congr rfl
  intro i _
  rw [hp.model_part hr hv,channel,norm_smul,Real.norm_of_nonneg (exp_pos _).le]

theorem suppress (hb : 1 < b) (hr : P.rotating ω) (hf : P.fixedInput ω) (hx : 0 < x₀) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ P.suppression ω b x₀ C c := by
  obtain ⟨C,c,hC,hc,_,ha⟩ := passageApproximation n k M g b x₀ P.σ hb hx hp.2.2.2
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [(resonant_atTop hr.2.2.1).eventually ha] with j hj
  intro l x hxi i hi
  have hzero : restrictVec (act (P.model l x) P.w) (P.G.part i) = 0 := by
    rw [← norm_eq_zero,hp.model_part hr hf.2.2.1]
    unfold l
    rw [turn_resonant P hr.2.2.1,hf.2.2.2.2.2.1 i hi,norm_zero,mul_zero]
  refine ⟨hzero,?_⟩
  have hh := (hj P hp rfl x hxi).abs_vector hf.2.1
  apply le_trans _ hh
  let I := P.G.part i
  have he := restrict_le (act (P.exact l x) P.w - act (P.model l x) P.w) I
  rwa [show restrictVec _ I = restrictVec (act (P.exact l x) P.w) I -
    restrictVec (act (P.model l x) P.w) (P.G.part i) from rfl,hzero,sub_zero] at he

end bounded
end Passage
end Crossing
