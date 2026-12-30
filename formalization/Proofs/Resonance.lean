module

public import Proofs.ManyGroups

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

theorem compact_parameters {ι : Type*} {f : Filter ι} {I : Set ℝ} {Q : ι → ℝ → Prop}
    (hc : IsCompact I) (h : ∀ a ∈ I, ∀ᶠ w in f ×ˢ 𝓝 a, Q w.1 w.2) :
    ∀ᶠ i in f, ∀ a ∈ I, Q i a := by
  have he : {w : ι × ℝ | Q w.1 w.2} ∈ f ×ˢ 𝓝ˢ I := hc.mem_prod_nhdsSet_of_forall h
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp he
  filter_upwards [hS] with i hi a ha
  exact hST (show (i,a) ∈ S ×ˢ T from ⟨hi,mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hT a ha)⟩)

namespace Passage
variable {ι : Type*} {f : Filter ι} {J : ι → ℕ} {A₀ U L : ι → ℝ} {ω z α : ℝ}

def detuned (P : Passage n k) (ω z : ℝ) (j : ℕ) (a : ℝ) :=
  resonant ω j + a*exp (-resonant ω j * P.action 0 z)

def spun (P : Passage n k) (ω l : ℝ) := P.turn P.w (-l*ω/2)

structure Resonance (P : Passage n k) (ω z α : ℝ) (f : Filter ι) (U L : ι → ℝ) : Prop where
  center : Tendsto U f atTop
  large : Tendsto L f atTop
  diff : Tendsto (fun u => L u-U u) f (𝓝 0)
  spin : Tendsto (fun u => P.spun ω (L u)) f (𝓝 P.w)
  linear : Tendsto (fun u => exp (U u*P.action 0 z) • (P.spun ω (L u) - P.w)) f
    (𝓝 ((-α*ω/2) • act P.J₀ P.w))

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem action_increases (hi : i < P.G.count) (hx : 0 ≤ x) (hy : x < y) :
    P.action i x < P.action i y := by
  have := hp.pos hi
  unfold action
  gcongr

theorem start_pos (hx : P.endpoint 0 < x) : 0 < P.action 0 x :=
  (hp.endpoint_action hp.groups.card_pos).ge.trans_lt
    (hp.action_increases hp.groups.card_pos (hp.endpoint_pos hp.groups.card_pos).le hx)

theorem resonance (hr : P.rotating ω) (hz : P.endpoint 0 < z)
    (hJ : Tendsto J f atTop) (ha : Tendsto A₀ f (𝓝 α)) :
    P.Resonance ω z α f (fun u => resonant ω (J u))
      (fun u => P.detuned ω z (J u) (A₀ u)) := by
  let U := fun u => resonant ω (J u)
  let d := fun u => A₀ u*exp (-U u * P.action 0 z)
  let s := fun u => -d u*ω/2
  have hu : Tendsto U f atTop := (resonant_atTop hr.2.2.1).comp hJ
  have hd : Tendsto d f (𝓝 0) := by
    unfold d
    simpa only [mul_zero] using ha.mul (tendsto_decay hu (hp.start_pos hz))
  have hs : Tendsto s f (𝓝 0) := by
    unfold s
    simpa only [neg_zero,zero_mul,zero_div] using (hd.neg.mul_const ω).div_const 2
  have he (u) : P.spun ω (P.detuned ω z (J u) (A₀ u)) = P.turn P.w (s u) := by
    change P.turn P.w (-(U u+d u)*ω/2) = _
    rw [show -(U u+d u)*ω/2 = s u + -U u*ω/2 by unfold s;ring,
      ← turn_add (hp.first_pair hr.1),turn_resonant P hr.2.2.1]
  have h' := turn_deriv (hp.first_pair hr.1) P.w 0
  refine ⟨hu,hu.atTop_add hd,?_,?_,?_⟩
  · exact hd.congr fun u => (add_sub_cancel_left (U u) (d u)).symm
  · simp_rw [he]
    simpa only [Function.comp_def,turn_zero] using h'.continuousAt.tendsto.comp hs
  have ht := (continuousAt_dslope_same.mpr h'.differentiableAt).tendsto.comp hs
  rw [dslope_same,h'.deriv,turn_zero] at ht
  apply (((ha.neg.mul_const ω).div_const 2).smul ht).congr
  intro u
  rw [he]
  have hscale : -A₀ u*ω/2 = exp (U u*P.action 0 z)*(s u-0) := by
    unfold s d
    rw [neg_mul (U u),exp_neg]
    field_simp
    ring
  rw [hscale,mul_smul,Function.comp_apply,sub_smul_dslope,turn_zero]

end bounded
end Passage
end Crossing
