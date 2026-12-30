module

public import Proofs.ResonanceSum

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

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem continuous_root (hr : P.rotating ω) (hf : P.fixedInput ω)
    {R : ℝ → ℝ} (hR : ∀ a, P.timeSum (P.mixWeight ω a) (R a) = 1) :
    Continuous R := by
  have hc (t : ℝ) : Continuous (fun a => P.timeSum (P.mixWeight ω a) t) := by
    simp only [mixture_eq hr]
    fun_prop
  have hmon (a) := hp.time_increasing (mix_weight_pos hf a)
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_order.mpr
  constructor
  · intro r hr'
    have h := (hmon a hr').trans_eq (hR a)
    filter_upwards [((hc r).tendsto a).eventually (gt_mem_nhds h)] with a' ha'
    exact (hmon a').lt_iff_lt.mp (lt_of_lt_of_eq ha' (hR a').symm)
  intro r hr'
  have h := (hR a).ge.trans_lt (hmon a hr')
  filter_upwards [((hc r).tendsto a).eventually (lt_mem_nhds h)] with a' ha'
  exact (hmon a').lt_iff_lt.mp ((hR a').trans_lt ha')

theorem mix (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) (hf : P.fixedInput ω) : P.mixture ω b := by
  have h₀ (a) := hp.time_root (mix_weight_pos hf a)
  have he (a t) : P.mixtureEquation ω a t ↔ P.timeSum (P.mixWeight ω a) t = 1 := by
    rw [mixture_eq hr]
    rfl
  refine ⟨fun a => by simp_rw [he]; exact h₀ a,?_⟩
  choose R hR using fun a => (h₀ a).exists
  have hc := hp.continuous_root hr hf hR
  intro B hB η hη
  suffices hh : ∀ᶠ j in atTop, ∀ a ∈ Icc (-B) B,
      ∃ xe, P.hitAt (P.detuned ω (P.endpoint P.starIndex) j a) b P.w xe ∧
        |P.detuned ω (P.endpoint P.starIndex) j a*(1+xe) -
          P.detuned ω (P.endpoint P.starIndex) j a*(1+P.endpoint P.starIndex)-R a| ≤ η by
    filter_upwards [hh] with j hj a ha
    obtain ⟨xe,hxe,ht⟩ := hj _ (abs_le.mp ha)
    exact ⟨xe,R a,hxe,(he a _).mpr (hR a),ht⟩
  apply compact_parameters isCompact_Icc
  intro a _
  let f : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝 a
  have hJ : Tendsto Prod.fst f atTop := tendsto_fst
  have hA : Tendsto Prod.snd f (𝓝 a) := tendsto_snd
  have hT : Tendsto (fun u => R u.2) f (𝓝 (R a)) := (hc.tendsto a).comp hA
  have h := hp.resonance hr (hp.strict_endpoints hr) hJ hA
  have hlim := hp.resonance_sum hr hf ⟨hp.strict_endpoints hr,le_rfl⟩ h hT
  rw [ite_eq_left rfl,← mixture_eq hr,hR] at hlim
  exact hp.time_accuracy hb hd hm (hp.endpoint_inside hb) h.large hT
    (V := fun _ => P.w) (.of_forall fun _ => ⟨hf.2.1,hf.2.2.1⟩) hlim hη

end bounded
end Passage
end Crossing
