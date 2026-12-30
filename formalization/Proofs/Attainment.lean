module

public import Proofs.CapLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}

theorem recoveryFromAttainment (n m : ℕ) (s M L ρ M₁ g F H₀ r : ℝ)
    (h : parameters n m s M L ρ) (hr : 0 < r) :
    ∃ C₀ C μ : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < μ ∧
    ∀ T : ℝ → Terminal n, admissibleTerminalFamily T m s M L ρ M₁ g F H₀ →
      attainedCuts T → ∀ η > (0 : ℝ), nearZero fun ε =>
        let t := T ε
        let W := t.spectralCap m s C₀
        t.majorizes W ∧ (t.G.cuts fun i => |t.loss .largest W i| ≤ η) ∧
        ∀ x ∈ Icc (t.c+r) t.b, t.Q .largest W x ≤ Real.exp (-μ/ε) ∧
          twoSided (t.Ux x * (t.Y x)⁻¹) (C*ε) ∧
          twoSided (t.Ux x * (t.correctedY x)⁻¹) (C*Real.exp (-μ/ε)) := by
  obtain ⟨C₀,h₀,hg⟩ := growthUpper n m s M L ρ h
  obtain ⟨K,μ,cₛ,hk,hm,hc,ht⟩ := terminalRecovery n M₁ L g F H₀
  have hr' := mul_pos hm hr
  have hu : 0 < μ*r/2 := by positivity
  refine ⟨C₀,2*K,μ*r/2,h₀,by positivity,hu,?_⟩
  intro T hT ha η hη
  let d := min (η/2) (μ*r/8)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hs : Tendsto (fun ε => C₀*scale m s ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (scale_tends h.1 h.2.2.1).const_mul C₀
  have he : Tendsto (fun ε => matrixCost n ^ 2 * K * exp (-(μ*r/4)/ε))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (small_exp (by positivity : 0 < μ*r/4)).const_mul (matrixCost n ^ 2 * K)
  unfold nearZero
  filter_upwards [hT,ha d hd,hg,ht,near_pos,hs.eventually_lt_const hd,he.eventually_lt_const one_pos,
    (small_exp hu).eventually_lt_const hc,exp_small_eps hu] with ε hA hL hU hR hε hδ hχ hq he'
  dsimp only
  generalize h' : T ε = t at hA hL ⊢
  obtain ⟨hε',ht',ha'⟩ := hA
  subst ε
  let W := t.spectralCap m s C₀
  have hw : t.majorizes W := ht'.cap_majorizes hε (hU _ _ _ ha').2.1
  have hl : t.G.cuts fun i => |t.loss .largest W i| ≤ 2*d := by
    intro i hi
    rw [show W = t.spectralCap m s C₀ from rfl, ht'.cap_loss hε ha'.2.2.1.continuous]
    apply (abs_sub _ _).trans
    rw [abs_of_pos (mul_pos h₀ (scale_pos m s hε))]
    linarith [show |growth t.A t.ε (t.G.q i) t.b t.a - S t.A (t.G.q i) t.b t.a| ≤ d from hL i hi]
  refine ⟨hw,fun i hi => (hl i hi).trans (by linarith [show d ≤ η/2 from min_le_left ..]),?_⟩
  obtain ⟨hf,_,hrc⟩ := hR t rfl ht'
  intro x hx
  have hx' : x ∈ Icc t.c t.b := ⟨(le_add_of_nonneg_right hr.le).trans hx.1,hx.2⟩
  have hl' : t.G.cuts fun i => t.loss .largest W i ≤ μ*r/4 := by
    intro i hi
    linarith [(abs_le.mp (hl i hi)).2,show d ≤ μ*r/8 from min_le_right ..]
  have hh := ht'.Q_distance hε hm hr hf hl' hχ.le hx
  obtain ⟨hy,_,hz⟩ := ((hrc W hw).2 .largest).2.1 (.inr ⟨x,hx',hh.trans hq.le⟩) x hx'
  refine ⟨hh,hy.2.1.mono ?_,hz.mono ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (hh.trans he') hk.le]
  exact mul_le_mul (by linarith) hh (ht'.Qpos _ _ hx').le (by positivity)

end Crossing

