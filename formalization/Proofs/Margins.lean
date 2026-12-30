module

public import Proofs.MarginOrders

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

open Terminal.data

theorem recoveryMargins (n : ℕ) (M L g F H₀ σ C₀ M₂ δ : ℝ) (hs : 0 < σ) :
    ∃ (C C₁ cₛ : ℝ), 0 < C ∧ 0 < C₁ ∧ 0 < cₛ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
      ∀ W, T.majorizes W → ∀ p ∈ Icc T.c T.b, ∀ h : Gauge,
        T.fixedMargin W h p σ C ∧ T.weakMargin W h p C₀ C cₛ ∧
        (2 ≤ T.G.largest → T.sufficient W h p (C₁*T.Δ) → T.Q h W p ≤ C*ε) ∧
        (simplePairs T.G T.A T.c T.b M₂ δ →
          T.sufficient W h p (ε * Real.log (1/ε) - C₀*ε) → T.Q h W p ≤ C*ε) := by
  obtain ⟨K,μ,cₛ,hk,hm,hcₛ,h₀⟩ := terminalRecovery n M L g F H₀
  obtain ⟨D,hd,h₁⟩ := (integratedGaps n M L g F H₀).1
  obtain ⟨R,hr,h₂⟩ := (integratedGaps n M L g F H₀).2 M₂ δ
  let C := max (max 1 K) (max (2*K + (D+|C₀|)) (R * exp C₀))
  have hC : 1 ≤ C := le_max_of_le_left (le_max_left ..)
  have hu : Tendsto (fun ε => K*exp (-(σ/4)/ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (small_exp (by positivity : 0 < σ/4)).const_mul K
  have hl := small_exp (by positivity : 0 < 3*σ/4)
  refine ⟨C,D+1,cₛ,one_pos.trans_le hC,by positivity,hcₛ,?_⟩
  unfold nearZero at *
  filter_upwards [h₀,h₁,h₂,near_pos,eps_tends.eventually_lt_const zero_lt_one,small_constant H₀,
    hu.eventually_lt_const zero_lt_one,hl.eventually_lt_const hcₛ,
    scale_uniform n (D+lossCost n F L H₀ K) hs] with ε hv hD hR he he' ht ha hb hΔ
  intro T hT h W hw p hp o
  subst ε
  have hε : positiveTime T.ε := ⟨he,he'⟩
  obtain ⟨hf,_,hw'⟩ := hv T rfl h
  have hu := hD T rfl h
  have hh := hΔ _ h.sep.groups.largest_mem
  rw [← Terminal.delta_eq h.sep.groups] at hh
  refine ⟨?_,h.weak_result hε hk hd hu (hw' W hw) hp
    (le_max_of_le_right (le_max_left ..)),?_,?_⟩
  · intro hγ
    have hb' : exp (-3*σ/(4*T.ε)) ≤ cₛ := by
      rw [show -3*σ/(4*T.ε) = -(3*σ/4)/T.ε by ring];exact hb.le
    apply h.fixed_result he hs hk (hw' W hw) hp (le_max_of_le_left (le_max_right ..)) hb' ha.le
    exact fun _ hx => h.fixed_Q hε ht hk hm hf hw hu hh.1 hp hx hγ
  · intro hm' hγ
    exact (h.multi_sufficient he hu hp (hh.2 hm') hγ).trans (le_mul_of_one_le_left he.le hC)
  intro hP hγ
  exact (h.pair_sufficient he (hR T rfl h hP) hp hγ hr).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) he.le)

end Crossing

