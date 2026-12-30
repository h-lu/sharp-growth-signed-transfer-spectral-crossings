module

public import Proofs.LevelControl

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

/-- Estimates on the whole outgoing interval, using common constants. -/
structure ExitData (P : Passage n k) (l b x₀ c M K H C μ : ℝ) : Prop where
  one : 1 ≤ l
  rate : 1/l ≤ P.τ (1/l)
  det : P.connector.det ≠ 0
  cap : ∀ x ∈ Icc (-1) b, ‖P.A (1/l) x‖ ≤ b*|M|+1
  law : P.modelLaw l b c H
  err : 2*(C*exp (-μ*l^2)) ≤ 1
  approx : ∀ x ∈ Icc x₀ b, P.differentiableError l x C μ
  levels : ∀ v : Vec n, ‖v‖ = 1 → c ≤ ‖restrictVec v P.E‖ → P.levelControl l b x₀ K v

theorem exit_data (n k : ℕ) (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ) (hc : 0 < c)
    (hg : 0 < g) (M : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ x₀ ∈ Ioo 0 r, ∃ K H C μ : ℝ, 0 < K ∧ 0 < H ∧ 0 < C ∧ 0 < μ ∧
      ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
        positiveMinors P.connector δ → P.ExitData l b x₀ c M K H C μ := by
  obtain ⟨r,hr,hentry⟩ := uniform_entry n k M g hb hs hg
  obtain ⟨H,hH,hm⟩ := uniform_model n k M g hb hs hd hc
  refine ⟨r,hr,?_⟩
  intro x₀ hx
  obtain ⟨K,hK,he⟩ := hentry x₀ hx
  obtain ⟨C,μ,hC,hμ,hz,ha⟩ := passageApproximation n k M g b x₀ σ hb hx.1 hs
  have hgap : 0 < g*(b^2-1)/2 := by
    have : 0 < b^2-1 := by nlinarith
    positivity
  refine ⟨K,H,C,μ,hK,hH,hC,hμ,?_⟩
  filter_upwards [hm,he,ha,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tau_small n k (2*H+1) hgap,vanishing_inverse.eventually_le_const
      (by positivity : 0 < g/16),
    (gaussian_zero hμ C).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with l hm he ha hl hh hτ hsmall hhalf P hp hσ hmin
  have hl' := zero_lt_one.trans_le hl
  have hε : 0 < 1/l := by positivity
  have hi := (P.tau_bounds hl' hh).1
  have hz' := (hz P hp hσ).1.2.2.2.1
  specialize hm P hp hσ hmin
  specialize he P hp hσ
  specialize ha P hp hσ
  have hu : 2*(C*exp (-μ*l^2)) ≤ 1 := by linarith
  refine ⟨hl,hi,hz',he.2.1,hm,hu,ha,?_⟩
  intro v hv hv'
  obtain ⟨ho,h₀⟩ := he.2.2 v hv
  have hn := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv];norm_num)
  have hd' (x) (hx' : x ∈ Icc x₀ b) : |P.modelLevel l v x - P.trueLevel l v x| ≤ 1/l :=
    ((ha x hx').level hp.groups.dim_pos hn hu hl').trans (mul_le_of_le_one_right hε.le hu)
  have hf : 1/l ≤ P.modelLevel l v b := by
    apply le_trans _ (hm.final hp hv hv' hb hi hH)
    linarith [hτ P]
  apply levels hp hz' hl' hx.1 ho _ (hε.le.trans hf)
  · linarith [(abs_le.mp (hd' _ (right_mem_Icc.mpr ho.2.1.2))).2]
  change P.trueLevel l v x₀ ≤ -g/16 at h₀
  linarith [(abs_le.mp (hd' _ (left_mem_Icc.mpr ho.2.1.2))).2]

end Passage
end Crossing
