module

public import Proofs.SpectralMass
public import Proofs.FirstEnvelope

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

theorem attainedVolumes (n k : ℕ) (M g b σ δ c x₀ : ℝ)
    (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ) (hc : 0 < c) (hx : 0 < x₀) :
    ∃ C > (0 : ℝ), ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      positiveMinors P.connector δ →
      (∀ x ∈ Icc x₀ b, P.attained l x C) ∧ P.firstEnvelope l b c C ∧ P.realizes l C := by
  obtain ⟨E,hE,he⟩ := Passage.uniform_envelope n k M g hb hs hd hc
  obtain ⟨H,hH,hm⟩ := Passage.uniform_model n k M g hb hs hd hc
  obtain ⟨D,hD,hspec⟩ := Passage.spectral_mass n k M g hs
  obtain ⟨K,μ,hK,hμ,_,ha⟩ := passageApproximation n k M g b x₀ σ hb hx hs
  let C := max E (D+(1+H))
  have hC : D+(1+H) ≤ C := le_max_right ..
  have heC : E ≤ C := le_max_left ..
  refine ⟨C,hE.trans_le heC,?_⟩
  filter_upwards [he,hm,ha,eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (gaussian_zero hμ K).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with l he hm ha hl hlog hsmall P hp hσ hmin
  obtain ⟨he,hr,_⟩ := he P hp hσ hmin
  have hε := one_div_pos.mpr hl
  have ht := (P.tau_bounds hl hlog).1
  have ht' := hε.le.trans ht
  refine ⟨?_,?_,hr.mono hl heC⟩
  · intro x hxi j hj
    have hn := hx.le.trans hxi.1
    have hw := hspec P hp hσ _ hε _ hn j hj
    have hw' := (hm P hp hσ hmin).2.1 x ⟨hn,hxi.2⟩ j hj
    have hv := (ha P hp hσ _ hxi).volume hj hK.le (by linarith)
    have hg : |growth (P.A (1/l)) (1/l) j x (-1) - P.weightSum j x| ≤
        (1+H)*P.τ (1/l) := by
      rw [add_mul,one_mul]
      apply (abs_sub_le _ ((1/l)*log (vol j (P.model l x))) _).trans
      apply add_le_add _ hw'
      rw [growth,abs_sub_comm,← mul_sub,abs_mul,abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le hv).trans ht
    refine ⟨?_,hw.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le),
      hg.trans (mul_le_mul_of_nonneg_right (by linarith) ht')⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hC ht')
    rw [add_mul,abs_sub_comm]
    exact (abs_sub_le _ (P.weightSum j x) _).trans (add_le_add
      (hw.trans (mul_le_mul_of_nonneg_left ht hD.le)) (by rwa [abs_sub_comm]))
  intro v hv hE'
  obtain ⟨xe,z,hxe,hz,herr,hf⟩ := he v hv hE'
  exact ⟨xe,z,hxe,hz,herr.trans (mul_le_mul_of_nonneg_right heC ht'),
    hf.mono (div_le_div_of_nonneg_right heC hl.le)⟩

end Crossing
