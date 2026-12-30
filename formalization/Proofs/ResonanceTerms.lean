module

public import Proofs.Resonance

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
variable {ι : Type*} {f : Filter ι} {J : ι → ℕ} {A₀ U L T : ι → ℝ} {ω z α : ℝ}

namespace Resonance
variable (h : P.Resonance ω z α f U L)
include h

theorem early (hf : P.fixedInput ω) (hi : i < P.starIndex) :
    Tendsto (fun u => exp (U u*P.action 0 z) • P.amplitude i (P.spun ω (L u))) f
      (𝓝 (P.amplitude i ((-α*ω/2) • act P.J₀ P.w))) := by
  apply ((P.amplitude_cont i).continuousAt.tendsto.comp h.linear).congr
  intro u
  rw [Function.comp_apply,amplitude_scale]
  have hs (w : Vec n) : P.amplitude i (w-P.w) = P.amplitude i w - P.amplitude i P.w :=
    map_sub (toEuclideanLin _) w P.w
  rw [hs,hf.2.2.2.2.2.1 i hi,sub_zero]

theorem first (hr : P.rotating ω) (hf : P.fixedInput ω) (ht : Tendsto T f (𝓝 t)) :
    Tendsto (fun u => P.channel (L u) (z+T u/L u) 0 (P.spun ω (L u))) f
      (𝓝 (α^2*(P.d ω 0)^2*exp (2*P.γ 0*z*t))) := by
  have hh := tendsto_channel (P.tendsto_factor 0 z h.large h.diff ht) (h.early hf hr.1)
  rw [amplitude_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← exp_nat_mul] at hh
  push_cast at hh
  rw [d,ite_eq_right hr.1.ne]
  convert hh using 2
  rw [show 2*(P.γ 0*z*t) = 2*P.γ 0*z*t by ring]
  ring

theorem middle (hp : P.bounded M g) (hf : P.fixedInput ω) (hz : 0 < z)
    (ht : Tendsto T f (𝓝 t)) (hi : i < P.starIndex) (hi' : 0 < i) :
    Tendsto (fun u => P.channel (L u) (z+T u/L u) i (P.spun ω (L u))) f (𝓝 0) := by
  have hlt := hp.action_strict (hi.trans hp.star_lt) hi' hz
  have hh := tendsto_channel (P.tendsto_lower i h.large h.center h.diff ht hlt) (h.early hf hi)
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using hh

theorem last (hp : P.bounded M g) (hz : z = P.endpoint P.starIndex)
    (ht : Tendsto T f (𝓝 t)) :
    Tendsto (fun u => P.channel (L u) (z+T u/L u) P.starIndex (P.spun ω (L u))) f
      (𝓝 ((P.d ω P.starIndex)^2*exp (2*P.γ P.starIndex*z*t))) := by
  have hx : P.action P.starIndex z = 0 := hz ▸ hp.endpoint_action hp.star_lt
  have hf := P.tendsto_factor P.starIndex z h.large h.diff ht
  have he : Tendsto (fun u => exp (U u*P.action P.starIndex z) •
      P.amplitude P.starIndex (P.spun ω (L u))) f (𝓝 (P.amplitude P.starIndex P.w)) := by
    simp only [hx,mul_zero,exp_zero,one_smul]
    exact (P.amplitude_cont _).continuousAt.tendsto.comp h.spin
  have hh := tendsto_channel hf he
  rw [← exp_nat_mul] at hh
  push_cast at hh
  rw [show 2*(P.γ P.starIndex*z*t) = 2*P.γ P.starIndex*z*t by ring] at hh
  rw [d,ite_eq_left rfl]
  exact hh

end Resonance
end Passage
end Crossing
