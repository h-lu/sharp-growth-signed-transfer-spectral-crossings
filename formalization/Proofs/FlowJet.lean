module

public import Proofs.CompoundJet
public import Proofs.PassageProfile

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

namespace Whole
open Tail

def smoothControl (A : Path n) (K : ℝ) := controlled A K ∧ ContDiff ℝ 1 A ∧
  ∀ t, ‖deriv A t‖ ≤ K*shape t

theorem smoothControl.forward (h : smoothControl A K) :
    ContDiff ℝ 2 (fun t => U A 1 t 0) := by
  have hf := h.1.2.1
  have hd : Differentiable ℝ (fun t => U A 1 t 0) :=
    fun t => (forward_one hf t 0).differentiableAt
  have he := funext fun t => (forward_one hf t 0).deriv
  have h₁ : ContDiff ℝ 1 (fun t => U A 1 t 0) :=
    contDiff_one_iff_deriv.mpr ⟨hd,by rw [he];exact hf.mul (cont hf _ _)⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,he]
  exact ⟨hd,by simp,h.2.1.mul h₁⟩

theorem smoothControl.reverse (h : smoothControl A K) :
    ContDiff ℝ 2 (fun t => U A 1 0 t) := by
  have hf := h.1.2.1
  have hd : Differentiable ℝ (fun t => U A 1 0 t) :=
    fun t => (reverse_one hf t 0).differentiableAt
  have he := funext fun t => (reverse_one hf t 0).deriv
  have h₁ : ContDiff ℝ 1 (fun t => U A 1 0 t) :=
    contDiff_one_iff_deriv.mpr ⟨hd,by rw [he];exact ((cont_rev hf _ _).mul hf).neg⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,he]
  exact ⟨hd,by simp,(h₁.mul h.2.1).neg⟩

theorem control_box (n k : ℕ) (M : ℝ) : ∃ K > (0:ℝ), ∀ P ∈ Passage.box n k M,
    smoothControl P.central K := by
  obtain ⟨K,hK,hb⟩ := Passage.central_bound n k M
  exact ⟨K,hK,fun P h =>
    ⟨⟨hK,P.central_cont,fun t => (hb P h t).1⟩,P.central_smooth.of_le (by simp),
      fun t => (hb P h t).2⟩⟩

end Whole

namespace ExpScale
open Tail Whole
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ExpScale ι}
  {a : ι → ℝ} {v : ι → E} {f g : ι → ℝ → E}

theorem rapid.one (hc : ∀ᶠ z in S.along, ContDiffAt ℝ 1 (f z) (a z))
    (hv : S.fast (fun z => f z (a z))) (hd : S.fast (fun z => deriv (f z) (a z))) :
    S.rapid 1 a f := by
  refine ⟨hc,?_⟩
  intro j hj
  interval_cases j
  · simpa only [iteratedDeriv_zero] using hv
  simpa only [iteratedDeriv_one] using hd

theorem rapid.eq (hf : S.rapid j a f) (he : f =ᶠ[S.along] g) : S.rapid j a g := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,he] with i hi hie
    rwa [← hie]
  intro k hk
  exact (hf.2 _ hk).congr (he.mono fun z hz => by simp only [hz])

theorem rapid.translation (hc : ∀ᶠ z in S.along, ContDiff ℝ 2 (f z))
    (hv : S.fast (fun z => f z (a z) - v z))
    (hd : S.rapid 1 a (fun z => deriv (f z))) :
    S.rapid 2 a (fun z t => f z t - v z) := by
  have he (z : ι) : deriv (fun t => f z t - v z) = deriv (f z) := funext fun t => deriv_sub_const _
  refine rapid.two (hc.mono fun _ h => h.contDiffAt.sub contDiffAt_const) hv ?_ ?_
  · simp only [he];exact hd.value
  simpa only [he,iteratedDeriv_one] using hd.2 1 le_rfl

omit [NormedSpace ℝ E] in
theorem fast.from_decay (hd : S.diverges) (ha : S.fast (fun z => decay (a z)))
    (h : ∀ᶠ z in S.along, ‖v z‖ ≤ C * decay (a z)) : S.fast v := by
  apply ha.product hd (S.constant C)
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (decay_pos _).le,mul_comm]
  exact hz.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (decay_pos _).le)

omit [NormedSpace ℝ E] in
theorem fast.from_shape (hd : S.diverges) (ha : S.fast (fun z => decay (a z)))
    (h : ∀ᶠ z in S.along, ‖v z‖ ≤ C * shape (a z)) : S.fast v := by
  apply fast.from_decay hd ha (C := C)
  filter_upwards [h] with z hz
  exact hz.trans (mul_le_mul_of_nonneg_left (shape_le_decay _)
    (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) (shape_pos _)))

theorem field_rapid {A : ι → Path n} (hd : S.diverges) (ha : S.fast (fun z => decay (a z)))
    (h : ∀ᶠ z in S.along, smoothControl (A z) K) : S.rapid 1 a A := by
  refine rapid.one (h.mono fun z hz => hz.2.1.contDiffAt) ?_ ?_
  · exact fast.from_shape hd ha (C := K) (h.mono fun _ hz => hz.1.2.2 _)
  exact fast.from_shape hd ha (C := K) (h.mono fun _ hz => hz.2.2 _)

end ExpScale
end Crossing

