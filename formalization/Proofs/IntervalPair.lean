module

public import Proofs.OpenPairs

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

namespace Coupling
variable {J D B S : RMat n} {γ : ℕ → ℝ}

theorem independent {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ t, 0 ≤ f t)
    (ht : ∃ t, 0 < f t) (hxy : x < y) :
    ∃ t ∈ Ioo x y, ∃ s ∈ Ioo x y, t * f s - s * f t ≠ 0 := by
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hxy
  obtain ⟨w,hw⟩ := exists_between hz.1
  obtain ⟨t,ht',hnt⟩ : ∃ t ∈ Ioo x y, t ≠ 0 := by
    by_cases h : z = 0
    · exact ⟨w,⟨hw.1,hw.2.trans hz.2⟩,ne_of_lt (hw.2.trans_eq h)⟩
    exact ⟨z,hz,h⟩
  refine ⟨t,ht',?_⟩
  by_contra! he
  have hall : (fun s => t*f s) = fun s => s*f t := by
    apply (show AnalyticOnNhd ℝ (fun s => t*f s) univ from
      fun a h => analyticAt_const.mul (ha a h)).eq_of_eventuallyEq
      (show AnalyticOnNhd ℝ (fun s => s*f t) univ by intro a _;fun_prop) (z₀ := z)
    exact Eventually.mono (isOpen_Ioo.mem_nhds hz) fun s hs => sub_eq_zero.mp (he s hs)
  obtain ⟨a,hfa⟩ := ht
  have h₁ : t*f a = a*f t := congrFun hall a
  have h₂ : t*f (-a) = -a*f t := congrFun hall (-a)
  exact (mul_ne_zero hnt (add_pos_of_pos_of_nonneg hfa (hp (-a))).ne')
    (by rw [mul_add,h₁,h₂,neg_mul,add_neg_cancel])

theorem recover_pair {L : Subalgebra ℂ (Mat n)} {X Y : Mat n}
    (hx : t • X + a • Y ∈ L) (hy : s • X + b • Y ∈ L)
    (h : t*b - s*a ≠ 0) : X ∈ L := by
  have hs {Z : Mat n} (hz : Z ∈ L) (r : ℝ) : r • Z ∈ L := by
    rw [← Complex.coe_smul]
    exact L.smul_mem hz _
  have hm : (t*b-s*a) • X ∈ L := by
    convert L.sub_mem (hs hx b) (hs hy a) using 1
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,mul_comm b a,
      add_sub_add_right_eq_sub,sub_smul,mul_comm b t,mul_comm a s]
  simpa only [inv_smul_smul₀ h] using hs hm (t*b-s*a)⁻¹

theorem interval_full (hh : pair P.D P.B = ⊤) (hσ : 0 < P.σ) (he : 0 < ε) :
    generates (P.A ε) := by
  intro x y hxy
  let f := fun t => √ε/P.σ * profile P.ξ (t/(P.σ*√ε))
  have hf : AnalyticOnNhd ℝ f univ := by
    intro t _
    unfold f profile
    fun_prop
  have hp (u) : 0 ≤ f u := mul_nonneg (by positivity) (profile_nonneg ..)
  have hm : 0 < P.σ * √ε := by positivity
  have ht : ∃ t, 0 < f t := by
    refine ⟨(‖P.ξ‖+1)*(P.σ*√ε),?_⟩
    unfold f
    rw [mul_div_cancel_right₀ _ hm.ne']
    exact mul_pos (by positivity) ((profile_nonneg _ _).lt_of_ne (profile_ne _).symm)
  obtain ⟨t,ht,s,hs,hd⟩ := independent hf hp ht hxy
  let L := Algebra.adjoin ℂ (P.A ε '' Ioo x y)
  have h₁ : t • cx P.D + f t • cx P.B ∈ L := Algebra.subset_adjoin ⟨t,ht,rfl⟩
  have h₂ : s • cx P.D + f s • cx P.B ∈ L := Algebra.subset_adjoin ⟨s,hs,rfl⟩
  apply eq_top_iff.mpr
  rw [← hh]
  apply Algebra.adjoin_le
  intro Z hZ
  rcases hZ with rfl | (rfl : Z = cx P.B)
  · exact recover_pair h₁ h₂ hd
  rw [add_comm] at h₁ h₂
  exact recover_pair h₂ h₁ (by rwa [mul_comm (f s),mul_comm (f t)])

end Coupling
end Crossing
