module

public import Proofs.ExitLimit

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
variable {ι : Type*} {f : Filter ι} {L T U : ι → ℝ} {z : ℝ}

theorem tendsto_decay (hL : Tendsto L f atTop) (ha : 0 < a) :
    Tendsto (fun u => exp (-L u*a)) f (𝓝 0) := by
  simpa only [Function.comp_def,neg_mul,mul_neg,mul_comm a] using
    tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

theorem tendsto_factor (P : Passage n k) (i : ℕ) (z : ℝ) (hL : Tendsto L f atTop)
    (hd : Tendsto (fun u => L u-U u) f (𝓝 0)) (hT : Tendsto T f (𝓝 t)) :
    Tendsto (fun u => exp (L u*P.action i (z+T u/L u)-U u*P.action i z)) f
      (𝓝 (exp (P.γ i*z*t))) := by
  have h' := ((hd.mul_const (P.action i z)).add (((hT.div_atTop hL).div_const 2).const_add z
    |>.mul hT |>.const_mul (P.γ i))).rexp
  simp only [zero_mul,zero_div,add_zero,zero_add,← mul_assoc] at h'
  apply h'.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with u hu
  congr 1
  unfold action
  field_simp
  ring

theorem tendsto_lower (P : Passage n k) (i : ℕ) (hL : Tendsto L f atTop)
    (hU : Tendsto U f atTop) (hd : Tendsto (fun u => L u-U u) f (𝓝 0))
    (hT : Tendsto T f (𝓝 t)) (h : P.action i z < a) :
    Tendsto (fun u => exp (L u*P.action i (z+T u/L u)-U u*a)) f (𝓝 0) := by
  have ht := (P.tendsto_factor i z hL hd hT).mul (tendsto_decay hU (sub_pos.mpr h))
  simpa only [mul_zero,← exp_add,show ∀ u, L u*P.action i (z+T u/L u) - U u*P.action i z +
    -U u*(a-P.action i z) = L u*P.action i (z+T u/L u)-U u*a from fun _ => by ring] using ht

theorem zero_diff (L : ι → ℝ) (f : Filter ι) :
    Tendsto (fun u => L u - L u) f (𝓝 0) := by simp [tendsto_const_nhds]

theorem tendsto_channel {V : ι → Vec n} {v : Vec n} {e : ℝ}
    (h : Tendsto (fun u => exp (L u*P.action i (z+T u/L u)-U u*a)) f (𝓝 e))
    (hv : Tendsto (fun u => exp (U u*a) • P.amplitude i (V u)) f
      (𝓝 (P.amplitude i v))) :
    Tendsto (fun u => P.channel (L u) (z+T u/L u) i (V u)) f
      (𝓝 (‖P.amplitude i v‖^2 * e^2)) := by
  have ht := (h.smul hv).norm.pow 2
  simp only [smul_smul,← exp_add,sub_add_cancel] at ht
  rw [mul_comm,← sq_abs e,← Real.norm_eq_abs,← mul_pow,← norm_smul]
  exact ht

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem action_strict (hj : j < P.G.count) (hij : i < j) (hx : 0 < x) :
    P.action j x < P.action i x := by
  have hγ := (lt_add_of_pos_right (P.γ j) hp.gap_pos).trans_le (hp.separated hj hij)
  unfold action
  gcongr

theorem action_pos (hi : i < P.starIndex) :
    0 < P.action i (P.endpoint P.starIndex) :=
  (hp.endpoint_action hp.star_lt).ge.trans_lt
    (hp.action_strict hp.star_lt hi (hp.endpoint_pos hp.star_lt))

theorem action_neg (hi : i < P.G.count) (hs : P.starIndex < i) :
    P.action i (P.endpoint P.starIndex) < 0 :=
  (hp.action_strict hi hs (hp.endpoint_pos hp.star_lt)).trans_eq (hp.endpoint_action hp.star_lt)

theorem endpoint_inside (hb : 1 < b) : P.endpoint P.starIndex ∈ Ioo 0 b :=
  ⟨hp.endpoint_pos hp.star_lt,(hp.endpoint_one hp.star_le).trans_lt hb⟩

end bounded
end Passage
end Crossing
