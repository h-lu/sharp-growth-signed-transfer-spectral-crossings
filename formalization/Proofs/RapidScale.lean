module

public import Proofs.JetScale

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Real
variable {ι E F R : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedRing R]

namespace ExpScale
variable {S : ExpScale ι} {f g : ι → E} {a : ι → ℝ} {u v : ι → R} {K C : ℝ}
def diverges (S : ExpScale ι) := Tendsto S.size S.along atTop

theorem fast.mono {h : ι → F} (hf : S.fast f) (hh : ∀ᶠ z in S.along, ‖h z‖ ≤ ‖f z‖) :
    S.fast h := by
  obtain ⟨c,hc,hc'⟩ := hf
  exact ⟨c,hc,by filter_upwards [hh,hc'] with z hz ht;exact hz.trans ht⟩

theorem fast.congr (hf : S.fast f) (hh : f =ᶠ[S.along] g) : S.fast g :=
  hf.mono (hh.mono fun _ he => (congrArg norm he.symm).le)

theorem fast.zero (S : ExpScale ι) (E : Type) [NormedAddCommGroup E] : S.fast (fun _ => (0:E)) :=
  ⟨1,one_pos,Eventually.of_forall fun _ => by rw [norm_zero];exact (exp_pos _).le⟩

theorem fast.slow (hf : S.fast f) : S.moderate f := by
  obtain ⟨c,hc,h⟩ := hf
  apply moderate.bounded (K := 1)
  filter_upwards [h] with z hz
  exact hz.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
    (sq_nonneg _)))

theorem fast.tends (hf : S.fast f) (hd : S.diverges) : Tendsto f S.along (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := hf
  have hh : Tendsto (fun z => S.size z^2) S.along atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hd
  exact squeeze_zero_norm' h (tendsto_exp_atBot.comp (hh.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))

theorem diverges.absorb (hd : S.diverges) (hc : 0 < C) (K : ℝ) :
    ∀ᶠ z in S.along, K * S.size z ≤ C * (S.size z)^2 := by
  filter_upwards [hd.eventually (eventually_ge_atTop (K/C)),S.one] with z hz h
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [mul_comm];exact (div_le_iff₀ hc).mp hz) (zero_le_one.trans h)

theorem fast.product {g : ι → F} {H : Type} [NormedAddCommGroup H] {h : ι → H}
    (hf : S.fast f) (hd : S.diverges) (hg : S.moderate g)
    (hh : ∀ᶠ z in S.along, ‖h z‖ ≤ ‖f z‖ * ‖g z‖) : S.fast h := by
  obtain ⟨b,hb,hb'⟩ := hf
  obtain ⟨c,_,hc'⟩ := hg
  refine ⟨b/2,by positivity,?_⟩
  filter_upwards [hb',hc',hh,hd.absorb (half_pos hb) c] with z h₁ h₂ h₃ h₄
  refine (h₃.trans (mul_le_mul h₁ h₂ (norm_nonneg _) (exp_pos _).le)).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem fast.mul (hu : S.fast u) (hd : S.diverges) (hv : S.moderate v) :
    S.fast (fun z => u z * v z) :=
  hu.product hd hv (Eventually.of_forall fun _ => norm_mul_le ..)

theorem moderate.mul_fast (hu : S.moderate u) (hd : S.diverges) (hv : S.fast v) :
    S.fast (fun z => u z * v z) :=
  hv.product hd hu (Eventually.of_forall fun _ => (norm_mul_le ..).trans_eq (mul_comm ..))

theorem moderate.smul_fast [NormedSpace ℝ E] (ha : S.moderate a) (hd : S.diverges) (hf : S.fast f) :
    S.fast (fun z => a z • f z) :=
  hf.product hd ha (Eventually.of_forall fun _ => ((norm_smul ..).trans (mul_comm ..)).le)

theorem fast.add (hf : S.fast f) (hd : S.diverges) (hg : S.fast g) :
    S.fast (fun z => f z + g z) := by
  obtain ⟨b,hb,hb'⟩ := hf
  obtain ⟨c,hc,hc'⟩ := hg
  let d := min b c
  have hp : 0 < d := lt_min hb hc
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [S.one,hb',hc',hd.absorb (half_pos hp) 1] with z hz hf hg ha
  have h₁ := hf.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (show d ≤ b from min_le_left ..)) (sq_nonneg _)))
  have h₂ := hg.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (show d ≤ c from min_le_right ..)) (sq_nonneg _)))
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_two,show -(d/2) * S.size z ^ 2 = -d*S.size z^2 + d/2*S.size z^2 from by ring,exp_add]
  exact mul_le_mul_of_nonneg_left ((by linarith : 2 ≤ d/2*S.size z^2 + 1).trans
    (add_one_le_exp _)) (exp_pos _).le

theorem fast.neg (hf : S.fast f) : S.fast (fun z => -f z) :=
  hf.mono (Eventually.of_forall fun _ => (norm_neg _).le)

theorem fast.sub (hf : S.fast f) (hd : S.diverges) (hg : S.fast g) :
    S.fast (fun z => f z - g z) := by simpa only [sub_eq_add_neg] using hf.add hd hg.neg

theorem fast.sum {κ : Type} {f : κ → ι → E} (hd : S.diverges) (s : Finset κ)
    (h : ∀ i ∈ s, S.fast (f i)) : S.fast (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using fast.zero S E
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add hd (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end ExpScale
end Crossing

