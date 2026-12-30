module

public import Proofs.GapBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Volterra

theorem smooth_deriv_Icc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y Y' : ℝ → E} (hab : a < b) (hc : ContinuousOn Y' (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Y (Y' x) (Icc a b) x) :
    ContDiffOn ℝ 1 Y (Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  rw [contDiffOn_one_iff_derivWithin hu]
  exact ⟨fun x hx => (hd x hx).differentiableWithinAt,
    hc.congr fun x hx => (hd x hx).derivWithin (hu x hx)⟩

theorem smooth_U (hab : a < b) (hc : ContinuousOn A (Icc a b)) (ht : t ∈ Icc a b) (ε : ℝ) :
    ContDiffOn ℝ 1 (fun x => U A ε x t) (Icc a b) := by
  have hu := continuous_U (cont_int hc hab.le) (iw ht) ε
  rw [uIcc_of_le hab.le] at hu
  exact smooth_deriv_Icc (Y' := fun x => ε⁻¹ • (A x * U A ε x t))
    hab ((hc.mul hu).const_smul (ε⁻¹)) (fun _ hx => deriv_U hab.le hc ht hx ε)

theorem smooth_reverse_U (hab : a < b) (hc : ContinuousOn A (Icc a b)) (ht : t ∈ Icc a b)
    (ε : ℝ) : ContDiffOn ℝ 1 (fun x => U A ε t x) (Icc a b) :=
  ((starL' ℝ (A := Mat n)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (smooth_U hab (A := dual A) hc.star.neg ht ε)).congr fun _ hx =>
    (backward_eq hab.le (cont_int hc hab.le) (iw ht) (iw hx) ε).symm

theorem affine_flow {z : ℝ} (hab : a < b) (hc : ContinuousOn A (Icc a b))
    (hz : 0 < z) (hε : 0 < ε) (hδ : 0 < δ)
    (hm : MapsTo (fun y => t+ε/δ*y) (Icc 0 z) (Icc a b)) :
    U A ε (t+ε/δ*z) t = U (fun y => A (t+ε/δ*y)) δ z 0 := by
  let f := fun y => t+ε/δ*y
  have ht : t ∈ Icc a b := by simpa using hm (left_mem_Icc.mpr hz.le)
  have hf : ContDiffOn ℝ 1 f (Icc 0 z) := by unfold f;fun_prop
  have hd (y : ℝ) : HasDerivAt f (ε/δ) y := by
    simpa [f] using! (((hasDerivAt_id' y).const_mul (ε/δ)).const_add t)
  have hy : Evolves (A ∘ f) δ 0 z ((fun u => U A ε u t) ∘ f) := by
    apply evolves_classical ((smooth_U hab hc ht ε).comp hf hm) hz.le
    intro y hy
    have h := (deriv_U hab.le hc ht (hm hy) ε).scomp_of_eq y
      (hd y).hasDerivWithinAt hm rfl
    rw [smul_smul,show ε/δ * ε⁻¹ = δ⁻¹ by field_simp] at h
    exact h
  have h := hy.eval (hc.comp hf.continuousOn hm) (left_mem_Icc.mpr hz.le) (right_mem_Icc.mpr hz.le)
  simpa only [Function.comp_def,f,mul_zero,add_zero,U_aa,mul_one] using h

namespace BlockFlows
open Real
variable {E : Path n} {z : ℝ}

theorem short_estimate [NeZero n] (hu : estimate n n M 1 1 (M+K) C δ)
    (hA : regular 1 M a b A) (hE : ContinuousOn E (Icc a b))
    (hb : ∀ y ∈ Icc a b, ‖E y‖ ≤ K*ε) (hM : 0 ≤ M) (hK : 0 ≤ K) (hab : a < b)
    (hε : 0 < ε) (hδ : positiveTime δ) (hs : ε ≤ δ^2)
    (hz : z ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc a b) (hx : t+ε/δ*z ≤ b) :
    ‖U (A+E) ε (t+ε/δ*z) t‖ ≤ exp ((z*alpha (A t) 0+C*scale n 1 δ)/δ) := by
  have hd := hδ.1
  let f := fun y => t+ε/δ*y
  have hf : Continuous f := by unfold f;fun_prop
  have hε' : ε ≤ δ := hs.trans (by nlinarith [hδ.2])
  have hε'' : ε/δ ≤ δ := (div_le_iff₀ hd).mpr (by nlinarith)
  have hm : MapsTo f (Icc 0 z) (Icc a b) := by
    intro y hy
    exact ⟨ht.1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hy.1)),
      (add_le_add_right (mul_le_mul_of_nonneg_left hy.2 (by positivity)) _).trans hx⟩
  let B : Path n := fun _ => A t
  let W := (A+E) ∘ f - B
  have ha : admissible n 1 M 1 1 0 z B := by
    refine ⟨hz.1.le,by simpa using hz.2,regular_one continuousOn_const
      (fun _ _ => hA.bound _ ht) ?_,fun _ _ => diskCap.full _ _⟩
    intro x _ y _
    rw [show B x = B y from rfl,sub_self,norm_zero]
    positivity
  have hw : ContinuousOn W (Icc 0 z) :=
    ((hA.continuous.add hE).comp hf.continuousOn hm).sub continuousOn_const
  have hwb (y) (hy : y ∈ Icc 0 z) : ‖W y‖ ≤ (M+K)*δ := by
    have h₁ := hA.lip (hm hy) ht
    have hsub : |f y - t| ≤ δ := by
      have hp := hy.1
      unfold f
      rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (hy.2.trans hz.2)).trans hε''
    change ‖A (f y)+E (f y)-A t‖ ≤ _
    rw [add_sub_right_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left hsub hM))
      ((hb _ (hm hy)).trans (mul_le_mul_of_nonneg_left hε' hK)))
  have hu' := hu _ _ _ _ ha hw hwb 0 (left_mem_Icc.mpr hz.1.le) z (right_mem_Icc.mpr hz.1.le)
  have hS : S B 1 z 0 = z*alpha (A t) 0 := by simp [S,B,sigma_one]
  simp only [hS,W,add_sub_cancel] at hu'
  rw [affine_flow hab (hA.continuous.add hE) hz.1 hε hd hm]
  exact hu'


theorem short_pair [NeZero n] (hu : estimate n n M 1 1 (M+K) C δ)
    (hA : regular 1 M a b A) (hE : ContinuousOn E (Icc a b))
    (hb : ∀ y ∈ Icc a b, ‖E y‖ ≤ K*ε) (hM : 0 ≤ M) (hK : 0 ≤ K) (hab : a < b)
    (hε : 0 < ε) (hδ : positiveTime δ) (hs : ε ≤ δ^2)
    (hz : z ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc a b) (hx : t+ε/δ*z ≤ b) :
    ‖U (A+E) ε (t+ε/δ*z) t‖ ≤ exp ((z*alpha (A t) 0+C*scale n 1 δ)/δ) ∧
    ‖U (A+E) ε t (t+ε/δ*z)‖ ≤ exp ((-z*alpha (A t) (n-1)+C*scale n 1 δ)/δ) := by
  refine ⟨short_estimate hu hA hE hb hM hK hab hε hδ hs hz ht hx,?_⟩
  have h' : ∀ y ∈ Icc a b, ‖dual E y‖ ≤ K*ε := fun y hy => by simpa [dual] using hb y hy
  have hp := short_estimate hu hA.dual (E := dual E) hE.star.neg h' hM hK hab hε hδ hs hz ht hx
  have hd := hδ.1
  have hz' := hz.1
  have hx' : t+ε/δ*z ∈ Icc a b := ⟨ht.1.trans (le_add_of_nonneg_right (by positivity)),hx⟩
  have hm : dual (A+E) = dual A + dual E := by ext;simp [dual,add_comm]
  have ht' : alpha (dual A t) 0 = -alpha (A t) (n-1) := alpha_dual _
  rw [ht',mul_neg,← neg_mul] at hp
  rw [← backward_eq hab.le (cont_int (hA.continuous.add hE) hab.le) (iw ht) (iw hx'),
    backward,norm_star,hm]
  exact hp

end BlockFlows
end Crossing
