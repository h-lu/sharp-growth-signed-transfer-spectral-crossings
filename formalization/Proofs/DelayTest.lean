module

public import Proofs.OpenComponent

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

theorem differentiableError.continuous_l (h : P.differentiableError l x C c) :
    ContinuousAt (fun u => ‖act (P.exact u x) P.w‖) l := by
  have hm : Continuous (fun u => P.model u x) := by
    unfold model
    exact (((P.free_cont.comp (by fun_prop : Continuous (fun u : ℝ => u*x^2/2))).mul
      continuous_const).mul (P.free_cont.comp (by fun_prop : Continuous (fun u : ℝ => -u/2))))
  have he : ContinuousAt (fun u => P.exact u x) l := by
    have hh : ContinuousAt (fun u => P.exact u x - P.model u x) l := h.2.1.continuousAt
    simpa only [Pi.add_def,sub_add_cancel] using hh.add hm.continuousAt
  exact (((applyVector (ι := Fin n) P.w).continuous.continuousAt.comp he)).norm

theorem levelControl.delayed_iff (h : P.levelControl l b x₀ K P.w)
    (hl : 0 < l) (hK : 0 < K) (hx : x ∈ Icc x₀ b) (hv : ‖P.w‖ = 1) :
    l ∈ P.delayed b x ↔ ‖act (P.exact l x) P.w‖ < 1 := by
  have hn : P.w ≠ 0 := norm_ne_zero_iff.mp (by rw [hv];norm_num)
  have hr : 0 < radius (P.A (1/l)) (1/l) (-1) P.w x :=
    norm_pos_iff.mpr (Spectral.act_nonzero (P.exact_det l x) hn)
  change _ ↔ radius (P.A (1/l)) (1/l) (-1) P.w x < 1
  rw [← level_neg (one_div_pos.mpr hl) hr]
  change _ ↔ P.trueLevel l P.w x < 0
  constructor
  · rintro ⟨_,xe,hxe,he⟩
    obtain ⟨hi,h₀⟩ := h.inside xe hxe
    linarith [h.slope x hx xe hi he.le,mul_pos hK (sub_pos.mpr he)]
  intro hn'
  obtain ⟨xe,hxe⟩ := h.hit
  obtain ⟨hi,h₀⟩ := h.inside xe hxe
  refine ⟨hl,xe,hxe,lt_of_not_ge fun he => ?_⟩
  linarith [h.slope xe hi x hx he,mul_nonneg hK.le (sub_nonneg.mpr he)]

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem delay_test (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hf : P.fixedInput ω) (hx : x ∈ Ioo 0 b) :
    ∀ᶠ l in atTop, (l ∈ P.delayed b x ↔ ‖act (P.exact l x) P.w‖ < 1) ∧
      (l ∈ P.delayed b x → P.delayed b x ∈ 𝓝 l) := by
  obtain ⟨x₀,hx₀,K,hK,he⟩ := hp.exit_estimates hb hd hm hx.1
  obtain ⟨C,c,_,_,_,ha⟩ := passageApproximation n k M g b x₀ P.σ hb hx₀.1 hp.2.2.2
  have hx' : x ∈ Icc x₀ b := ⟨hx₀.2.le,hx.2.le⟩
  have htest : ∀ᶠ l in atTop, l ∈ P.delayed b x ↔ ‖act (P.exact l x) P.w‖ < 1 := by
    filter_upwards [he,eventually_gt_atTop (0:ℝ)] with l hu hl
    exact (hu P.w hf.2.1 hf.2.2.1).delayed_iff hl hK hx' hf.2.1
  obtain ⟨r,hr⟩ := eventually_atTop.1 htest
  filter_upwards [eventually_gt_atTop r,ha] with l hl ha'
  refine ⟨hr l hl.le,?_⟩
  intro hy
  have hc := (ha' _ hp rfl _ hx').continuous_l
  filter_upwards [lt_mem_nhds hl,hc.eventually (gt_mem_nhds ((hr _ hl.le).mp hy))] with t ht h
  exact (hr t ht.le).mpr h

end bounded
end Passage
end Crossing
