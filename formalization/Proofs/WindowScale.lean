module

public import Proofs.DelayTest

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

def width (P : Passage n k) (ω x : ℝ) (j : ℕ) :=
  (P.d ω 0)⁻¹*exp (-resonant ω j*P.action 0 x)

def windowPoint (P : Passage n k) (ω x : ℝ) (j : ℕ) (a : ℝ) :=
  resonant ω j+a*P.width ω x j

theorem fixedInput.width_pos (hf : P.fixedInput ω) (x : ℝ) (j : ℕ) : 0 < P.width ω x j :=
  mul_pos (inv_pos.mpr (hf.2.2.2.2.2.2.2 0 (Nat.zero_le _))) (exp_pos _)

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem window_scale (hb : 1 < b) (hr : P.rotating ω) (hf : P.fixedInput ω)
    (hx : x ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex))
    (hJ : Tendsto J f atTop) (ha : Tendsto A₀ f (𝓝 α)) :
    let W := fun u => P.windowPoint ω x (J u) (A₀ u)
    Tendsto W f atTop ∧ Tendsto (fun u => ‖act (P.exact (W u) x) P.w‖) f (𝓝 |α|) := by
  have hd := hf.2.2.2.2.2.2.2 0 (Nat.zero_le _)
  have h := hp.resonance hr hx.1 hJ (ha.mul_const (P.d ω 0)⁻¹)
  have hw (u : ι) : P.windowPoint ω x (J u) (A₀ u) =
      P.detuned ω x (J u) (A₀ u * (P.d ω 0)⁻¹) := by
    rw [windowPoint,width,detuned,mul_assoc]
  have hxb : x ∈ Ioo 0 b := ⟨(hp.endpoint_pos hp.groups.card_pos).trans hx.1,
    hx.2.trans (hp.endpoint_inside hb).2⟩
  have hm := hp.interior_sum hr hf hx h
  rw [← mul_pow,mul_assoc,inv_mul_cancel₀ hd.ne',mul_one] at hm
  dsimp only
  simp_rw [hw]
  exact ⟨h.large,hp.exact_norm_limit hb hxb (abs_nonneg _) h.large tendsto_const_nhds
    (.of_forall fun _ => hf.2.1) (by rwa [sq_abs])⟩

theorem window_out (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) (hf : P.fixedInput ω)
    (hx : x ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex)) (ha : 1 < |a|) :
    ∀ᶠ j in atTop, P.windowPoint ω x j a ∉ P.delayed b x := by
  have hxb : x ∈ Ioo 0 b := ⟨(hp.endpoint_pos hp.groups.card_pos).trans hx.1,
    hx.2.trans (hp.endpoint_inside hb).2⟩
  obtain ⟨hl,h⟩ := hp.window_scale hb hr hf hx (tendsto_id : Tendsto (@id ℕ) atTop atTop)
    (tendsto_const_nhds (x := a))
  filter_upwards [hl.eventually (hp.delay_test hb hd hm hf hxb),
    h.eventually (lt_mem_nhds ha)] with j hj hn
  exact fun he => (hj.1.mp he).not_ge hn.le

theorem window_in (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) (hf : P.fixedInput ω)
    (hx : x ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex)) (ha : a < 1) :
    ∀ᶠ j in atTop, ∀ w ∈ Icc (-a) a, P.windowPoint ω x j w ∈ P.delayed b x := by
  have hxb : x ∈ Ioo 0 b := ⟨(hp.endpoint_pos hp.groups.card_pos).trans hx.1,
    hx.2.trans (hp.endpoint_inside hb).2⟩
  apply compact_parameters isCompact_Icc
  intro w hw
  have hlt : |w| < 1 := (abs_le.mpr hw).trans_lt ha
  obtain ⟨hl,h⟩ := hp.window_scale hb hr hf hx (f := (atTop : Filter ℕ) ×ˢ 𝓝 w)
    tendsto_fst tendsto_snd
  filter_upwards [hl.eventually (hp.delay_test hb hd hm hf hxb),
    h.eventually (gt_mem_nhds hlt)] with u hu hn
  exact hu.1.mpr hn

end bounded
end Passage
end Crossing
