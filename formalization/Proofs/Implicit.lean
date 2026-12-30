module

public import Proofs.Power

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Cluster
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {p : E × ℂ → ℂ} {x : E} {z : ℂ}

theorem invertible_scalar (L : ℂ →L[ℂ] ℂ) (h : L 1 ≠ 0) : L.IsInvertible := by
  let A : ℂ ≃ₗ[ℂ] ℂ := LinearEquiv.smulOfUnit (Units.mk0 (L 1) h)
  refine ⟨A.toContinuousLinearEquiv,ContinuousLinearMap.ext_ring ?_⟩
  exact mul_one (L 1)

theorem extend {f : E → ℂ} (hf : ContDiffAt ℂ 2 f x) :
    ∃ c : E → ℂ, ContDiff ℝ 2 c ∧ c =ᶠ[𝓝 x] f := by
  have hh := (hf.restrict_scalars ℝ).eventually (by norm_num)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨β,hβ,hβ',hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (isOpen_ball (x := x)) isClosed_closedBall (closedBall_subset_ball (half_lt_self hr))
  let g := fun y => x + β y • (y-x)
  have hg : ContDiff ℝ 2 g := contDiff_const.add (hβ.smul (contDiff_id.sub contDiff_const))
  have hm : ∀ y, g y ∈ ball x r := by
    intro y
    by_cases hy : β y = 0
    · simpa [g,hy] using (mem_ball_self hr : x ∈ ball x r)
    have he : y ∈ Function.support β := hy
    rw [hs] at he
    unfold g
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (hβ' ⟨y,rfl⟩).1]
    rw [mem_ball,dist_eq_norm] at he
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ' ⟨y,rfl⟩).2).trans_lt he
  refine ⟨f ∘ g, contDiff_iff_contDiffAt.mpr (fun y => ?_),?_⟩
  · have h : ContDiffAt ℝ 2 f (g y) := hr' (hm y)
    exact h.comp y hg.contDiffAt
  filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy
  simp [g,(h1 y).mp hy]

omit [FiniteDimensional ℂ E] in
theorem partial_z (hp : ContDiff ℂ 2 p) (x : E) (z : ℂ) :
    HasDerivAt (fun w => p (x,w)) (fderiv ℂ p (x,z) (0,1)) z :=
  (hp.differentiable (by norm_num) (x,z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk (hasDerivAt_id' z))


theorem center (hp : ContDiff ℂ 2 p) (hp0 : p (x,z) = 0)
    (hp1 : deriv (fun w => p (x,w)) z ≠ 0) :
    ∃ (c : E → ℂ) (L : ℝ), ContDiff ℝ 2 c ∧ 0 < L ∧
      ∀ᶠ q in 𝓝 (x,z), ‖q.2 - c q.1‖ ≤ L * ‖p q‖ := by
  let u := ((x,(0:ℂ)),z)
  let F : (E × ℂ) × ℂ → ℂ := fun y => p (y.1.1, y.2) - y.1.2
  have hF : ContDiff ℂ 2 F :=
    (hp.comp ((contDiff_fst.fst).prodMk contDiff_snd)).sub contDiff_fst.snd
  have h0 : F u = 0 := by simp [F,u,hp0]
  have hi : ((fderiv ℂ F u).comp (ContinuousLinearMap.inr ℂ (E × ℂ) ℂ)).IsInvertible := by
    apply invertible_scalar
    change fderiv ℂ F u (0,1) ≠ 0
    have h := (partial_z hF u.1 z).deriv
    rw [show fderiv ℂ F u (0,1) = deriv (fun w => F (u.1,w)) z from h.symm]
    simpa only [F,u,sub_zero] using hp1
  have h := hF.contDiffAt (x := u)
  let g := h.implicitFunction (by norm_num) hi
  have hg : ContDiffAt ℂ 2 g (x,0) := h.contDiffAt_implicitFunction (by norm_num) hi
  have hge : ∀ᶠ y in 𝓝 u, F y = F u ↔ g y.1 = y.2 :=
    h.eventually_apply_eq_iff_implicitFunction (by norm_num) hi
  have hg' : ContDiffAt ℂ 2 (fun y => g (y,0)) x :=
    hg.comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨c,hc,he⟩ := extend hg'
  obtain ⟨L,V,hV,hL⟩ := (hg.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have hp' : Tendsto p (𝓝 (x,z)) (𝓝 0) := hp0 ▸ hp.continuous.tendsto _
  have h1 := (continuous_fst (X := E) (Y := ℂ)).tendsto (x,z)
  have h2 := (continuous_snd (X := E) (Y := ℂ)).tendsto (x,z)
  have h3 := h1.prodMk_nhds hp'
  have h4 := h1.prodMk_nhds (tendsto_const_nhds (x := (0:ℂ)))
  refine ⟨c,L+1,hc,by positivity,?_⟩
  filter_upwards [h1.eventually he,h3.eventually hV,h4.eventually hV,
    (h3.prodMk_nhds h2).eventually hge] with q heq hv hw hh
  have ha : g (q.1,p q) = q.2 := hh.mp (by rw [h0]; exact sub_self _)
  have hb := hL.dist_le_mul (q.1,p q) hv (q.1,0) hw
  rw [ha,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _),dist_eq_norm] at hb
  rw [heq]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end Cluster
end Crossing
