module

public import Proofs.PrefixCut
public import Proofs.MarginEstimates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

theorem gap_uniform (hg : 0 < g) (hd : 0 < δ) (hb : 0 < B) (hD : 0 < D) :
    ∃ η > (0 : ℝ), ∀ ε τ : ℝ, 0 < ε → ε ≤ τ → τ ≤ η →
      (δ+B)*exp ((2*D*τ-g)/ε) ≤ δ/2 := by
  have h : Tendsto (fun ε : ℝ => (δ+B)*exp (-(g/2)/ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (small_exp (by positivity : 0 < g/2)).const_mul (δ+B)
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h.eventually_lt_const (show 0 < δ/2 by positivity))
  change 0 < r at hr
  refine ⟨min r (g/(4*D)),by positivity,?_⟩
  intro ε τ he ht hu
  obtain ⟨hu,hv⟩ := le_min_iff.mp hu
  apply le_trans _ (le_of_lt (show (δ+B)*exp (-(g/2)/ε) < δ/2 from hs ⟨he,ht.trans hu⟩))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (by linarith [(le_div_iff₀ (by positivity : 0 < 4*D)).mp hv]) he.le)

theorem incoming_law (n : ℕ) (hb : 0 < B) (hd : 0 < δ) (hg : 0 < g) (hc : 0 < c) :
    ∃ η > (0 : ℝ), ∀ (out inn : Side n) (Z : Mat n) (ε τ C : ℝ),
      0 < ε → ε ≤ τ → τ ≤ η → out.valid ε τ B → inn.valid ε τ B → invBound Z B →
      onIncoming out inn Z δ → Side.gapCost n B c ≤ C → |log (δ/2/B)| ≤ C →
      incomingEstimate out inn Z ε τ g c C := by
  obtain ⟨η,hη,hm⟩ := gap_uniform hg hd hb (Side.gapCost_pos n hb hc)
  refine ⟨η,hη,?_⟩
  intro out inn Z ε τ C he ht hu ho hi hz ha hC hL hs v hv hv'
  let i := out.G.reach (inn.G.size 0)
  have hr := ho.1.reached (inn.G.size_le 0)
  have hk := ho.1.reach_le (inn.G.size_le 0)
  have hne := hi.incoming_ne (norm_ne_zero_iff.mp (by rw [hv];norm_num))
  obtain ⟨h₁,h₂⟩ := hi.gap_estimates he ht hb hc hs hv hv'
  have hl := (ha i le_rfl).near_lower hd hr.2 hz (z := inn.incident ε v) (by
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ δ+B)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm _ _ he ht hu) (norm_nonneg _))
  have hw := (small_loss ho.1 hz hb he hne hk (by positivity : 0 < δ/2) hl).mono
    (mul_le_mul_of_nonneg_right hL he.le)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hC (he.le.trans ht)),hw,
    ho.cut_error (loss_decreasing ho.1 hz.1 he hne) hk hw⟩

end Crossing

