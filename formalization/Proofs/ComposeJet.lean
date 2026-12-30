module

public import Proofs.RapidJet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Real
variable {ι E F R : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedRing R]

namespace ExpScale
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAlgebra ℝ R]
  {S : ExpScale ι} {d j : ℕ} {x : ι → ℝ} {f g : ι → ℝ → E}
  {a : ι → ℝ → ℝ} {u v : ι → ℝ → R}

theorem comp_deriv {f : ℝ → E} {a : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f (a x)) (ha : ContDiffAt ℝ 2 a x) :
    deriv (f ∘ a) x = deriv a x • deriv f (a x) :=
  ((hf.differentiableAt (by norm_num)).hasDerivAt.scomp _
    (ha.differentiableAt (by norm_num)).hasDerivAt).deriv

theorem comp_second {f : ℝ → E} {a : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f (a x)) (ha : ContDiffAt ℝ 2 a x) :
    deriv (deriv (f ∘ a)) x =
      deriv a x • (deriv a x • deriv (deriv f) (a x)) + deriv (deriv a) x • deriv f (a x) := by
  have he : deriv (f ∘ a) =ᶠ[𝓝 x] fun y => deriv a y • deriv f (a y) := by
    filter_upwards [ha.eventually (by norm_num),ha.continuousAt.eventually (hf.eventually
      (by norm_num))] with y hy hz
    exact comp_deriv hz hy
  have h₁ := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₃ := h₂.hasDerivAt.scomp x (ha.differentiableAt (by norm_num)).hasDerivAt
  rw [he.deriv_eq]
  exact (h₁.hasDerivAt.smul h₃).deriv

theorem grows.two (hc : ∀ᶠ z in S.along, ContDiffAt ℝ 2 (f z) (x z))
    (hv : S.moderate (fun z => f z (x z)))
    (hd : S.moderate (fun z => deriv (f z) (x z)))
    (hs : S.moderate (fun z => deriv (deriv (f z)) (x z))) :
    S.grows 2 x f := by
  refine ⟨hc,?_⟩
  intro j hj
  interval_cases j
  · simpa only [iteratedDeriv_zero] using hv
  · simpa only [iteratedDeriv_one] using hd
  rw [show 2 = 1+1 from rfl]
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hs

theorem rapid.two (hc : ∀ᶠ z in S.along, ContDiffAt ℝ 2 (f z) (x z))
    (hv : S.fast (fun z => f z (x z))) (hd : S.fast (fun z => deriv (f z) (x z)))
    (hs : S.fast (fun z => deriv (deriv (f z)) (x z))) :
    S.rapid 2 x f := by
  refine ⟨hc,?_⟩
  intro j hj
  interval_cases j
  · simpa only [iteratedDeriv_zero] using hv
  · simpa only [iteratedDeriv_one] using hd
  rw [show 2 = 1+1 from rfl]
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hs

theorem grows.second (h : S.grows 2 x f) : S.moderate (fun z => deriv (deriv (f z)) (x z)) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h.2 (0+1+1) le_rfl

theorem rapid.second (h : S.rapid 2 x f) : S.fast (fun z => deriv (deriv (f z)) (x z)) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h.2 (0+1+1) le_rfl

theorem rapid.derivative (h : S.rapid 2 x f) : S.fast (fun z => deriv (f z) (x z)) := by
  simpa only [iteratedDeriv_one] using h.2 1 (by decide)

theorem rapid.comp (hd : S.diverges) (ha : S.grows 2 x a)
    (hf : S.rapid 2 (fun z => a z (x z)) f) :
    S.rapid 2 x (fun z => f z ∘ a z) := by
  have ha' := ha.derivative (by decide)
  refine rapid.two ?_ hf.value ?_ ?_
  · filter_upwards [hf.1,ha.1] with z h₁ h₂
    exact h₁.comp _ h₂
  · apply (ha'.smul_fast hd hf.derivative).congr
    filter_upwards [hf.1,ha.1] with z h₁ h₂
    exact (comp_deriv h₁ h₂).symm
  apply ((ha'.smul_fast hd (ha'.smul_fast hd hf.second)).add hd
    (ha.second.smul_fast hd hf.derivative)).congr
  filter_upwards [hf.1,ha.1] with z h₁ h₂
  exact (comp_second h₁ h₂).symm

theorem grows.comp (ha : S.grows 2 x a)
    (hf : S.grows 2 (fun z => a z (x z)) f) :
    S.grows 2 x (fun z => f z ∘ a z) := by
  have ha' := ha.derivative (by decide)
  have hf' := hf.derivative (by decide)
  refine grows.two ?_ hf.value ?_ ?_
  · filter_upwards [hf.1,ha.1] with z h₁ h₂
    exact h₁.comp _ h₂
  · apply (ha'.smul hf').congr
    filter_upwards [hf.1,ha.1] with z h₁ h₂
    exact (comp_deriv h₁ h₂).symm
  apply ((ha'.smul (ha'.smul hf.second)).add (ha.second.smul hf')).congr
  filter_upwards [hf.1,ha.1] with z h₁ h₂
  exact (comp_second h₁ h₂).symm

end ExpScale
end Crossing

