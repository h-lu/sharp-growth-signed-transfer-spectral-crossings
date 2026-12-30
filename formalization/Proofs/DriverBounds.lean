module

public import Proofs.Kato

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
open Volterra
variable {n : ℕ} {ι : Type} [DecidableEq ι] {J : Finset ι}
  {Q : ι → Mat n → Mat n} {i j : ι} {a b c g x t M L F K M₂ : ℝ}
  {S : Set (Mat n)} {A P B : Path n} {Y X : Mat n}


def second (A : Path n) (c b M₂ : ℝ) : Prop :=
  ContDiffOn ℝ 2 A (Icc c b) ∧ ∀ x ∈ Icc c b, ‖iteratedDerivWithin 2 A (Icc c b) x‖ ≤ M₂

theorem der_cont_two (hcb : c < b) (h : ContDiffOn ℝ 2 A (Icc c b)) :
    ContDiffOn ℝ 1 (derivWithin A (Icc c b)) (Icc c b) :=
  ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Icc hcb)).mp h).2.2

theorem two_iff (hcb : c < b) : ContDiffOn ℝ 2 A (Icc c b) ↔
    DifferentiableOn ℝ A (Icc c b) ∧ ContDiffOn ℝ 1 (derivWithin A (Icc c b)) (Icc c b) := by
  change ContDiffOn ℝ (1+1) A (Icc c b) ↔ _
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hcb)]
  simp

theorem driver_bound (hs : IsCompact S) (hq : ∀ Y ∈ S, splitting J Q Y) (M M₂ : ℝ) :
    ∃ K > (0:ℝ), ∀ (A : Path n) (c b : ℝ), c < b → ContDiffOn ℝ 1 A (Icc c b) →
      (∀ x ∈ Icc c b, A x ∈ S ∧ ‖diffAt A c b x‖ ≤ M) →
      let B := driver J Q A c b
      (∀ x ∈ Icc c b, ‖B x‖ ≤ K) ∧
        (second A c b M₂ → ContDiffOn ℝ 1 B (Icc c b) ∧ ∀ x ∈ Icc c b, ‖diffAt B c b x‖ ≤ K) := by
  let T := S ×ˢ Metric.closedBall (0 : Mat n) M
  have ht : IsCompact T := hs.prod (isCompact_closedBall _ _)
  have hg : ∀ p ∈ T, ContDiffAt ℝ 1 (generator J Q) p :=
    fun p hp => generator_smooth (hq _ hp.1)
  obtain ⟨K,hK⟩ := ht.exists_bound_of_continuousOn (f := generator J Q)
    (fun p hp => (hg _ hp).continuousAt.continuousWithinAt)
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn (f := fderiv ℝ (generator J Q))
    (fun p hp => ((hg _ hp).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  refine ⟨1+|K| + |C| * (|M| + |M₂|),by positivity,?_⟩
  intro A c b hcb ha hm
  have hT : MapsTo (motion A c b) (Icc c b) T := by
    intro x hx
    exact ⟨(hm x hx).1,by simpa [motion] using (hm x hx).2⟩
  constructor
  · intro x hx
    exact (hK _ (hT hx)).trans (by linarith [le_abs_self K,show 0 ≤ |C| * (|M| + |M₂|) by positivity])
  intro h
  have hd := der_cont_two hcb h.1
  have hc : ContDiffOn ℝ 1 (motion A c b) (Icc c b) := ha.prodMk hd
  refine ⟨fun x hx => (hg _ (hT hx)).comp_contDiffWithinAt x (hc x hx),?_⟩
  intro x hx
  let p := (diffAt A c b x,iteratedDerivWithin 2 A (Icc c b) x)
  have he : HasDerivWithinAt (motion A c b) p (Icc c b) x := by
    unfold p
    rw [show (2:ℕ) = 1+1 by rfl, iteratedDerivWithin_succ,iteratedDerivWithin_one]
    exact (ha.differentiableOn one_ne_zero x hx).hasDerivWithinAt.prodMk
      (hd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hp : ‖p‖ ≤ |M| + |M₂| := by
    rw [Prod.norm_def]
    exact max_le (((hm x hx).2.trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (((h.2 x hx).trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hf := ((hg _ (hT hx)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt x he
  rw [diffAt,driver,hf.derivWithin (uniqueDiffOn_Icc hcb x hx)]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  exact (mul_le_mul ((hC _ (hT hx)).trans (le_abs_self _)) hp (norm_nonneg _) (abs_nonneg _)).trans
    (le_add_of_nonneg_left (by positivity))

end Spectral
end Crossing

