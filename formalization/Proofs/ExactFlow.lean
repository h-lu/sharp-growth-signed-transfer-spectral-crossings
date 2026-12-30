module

public import Proofs.Correction

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Green BlockFlows

theorem construct_V (ha : separated G A a c b M L g) (hp : spectralFrame G A P c b F)
    {Y : Path n} (hy : correction G (conjugated A P) (connection P c b) Y c b ε H₀) :
    ∃ V : Path n, (⟨G,A,a,c,b,ε,P,Y,V⟩ : Terminal n).equations H₀ := by
  let D := connection P c b
  let B := fun x => conjugated A P x - ε • G.diag (D x) - ε • G.diag (D x * Y x)
  have hd := hp.continuousD ha.cb
  have hc : ContinuousOn B (Icc c b) :=
    ((frame_reg ha hp).continuous.sub ((G.diagCLM.continuous.comp_continuousOn hd).const_smul ε)).sub
      ((G.diagCLM.continuous.comp_continuousOn (hd.mul hy.1.continuousOn)).const_smul ε)
  have hf (x) (hx : x ∈ Icc c b) : G.diag (B x) = B x := by
    simp only [B,Groups.diag_sub,Groups.diag_smul,Groups.diag_diag,hp.diagonal hx]
  have h0 := left_mem_Icc.mpr ha.cb.le
  refine ⟨fun x => U B ε x c,hy.1,smooth_U ha.cb hc h0 ε,U_aa _ _ _,
    hy.2.1,hy.2.2.1,?_⟩
  intro x hx
  obtain ⟨hz,hb,he⟩ := hy.2.2.2 x hx
  exact ⟨hz,hb,Groups.diag_U hc hf h0 hx ε,he,deriv_U ha.cb.le hc h0 hx ε⟩

theorem construct_KV (n : ℕ) (M L g F : ℝ) (hg : 0 < g) :
    ∃ H₀ > (0:ℝ), nearZero fun ε =>
      ∀ (G : Groups n) (A P : Path n) (a c b : ℝ),
        separated G A a c b M L g → spectralFrame G A P c b F →
        ∃ K V : Path n, (⟨G,A,a,c,b,ε,P,K,V⟩ : Terminal n).equations H₀ := by
  obtain ⟨C,hC,hc⟩ := BlockFlows.constants n M F (le_refl (0:ℝ)) hg
  have hm : 0 < g/2 := by positivity
  let H₀ := liftCost n C (F*F) (g/2)
  have hh : 0 < H₀ := lift_pos n hC (mul_self_nonneg F) hm
  have ht : Tendsto (fun ε => H₀*ε) (𝓝[>] 0) (𝓝 0) := by simpa using eps_tends.const_mul H₀
  refine ⟨H₀,hh,?_⟩
  unfold nearZero at *
  filter_upwards [near_pos,hc,ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
    with ε he h hk
  intro G A P a c b ha hp
  have hd : BlockFlows.decay G (conjugated A P) c b ε C (g/2) := by
    simpa only [add_zero] using h G A P 0 a c b L ha hp continuousOn_const
      (by simp) (by simp)
  obtain ⟨K,hK⟩ := exists_correction ha.groups (frame_reg ha hp).continuous ha.cb
    (fun _ hx => hp.diagonal hx) (hp.continuousD ha.cb) (fun _ hx => hp.normD hx)
    hC hm he hd hk.le
  exact ⟨K,construct_V ha hp hK⟩

theorem Terminal.equations.mono (h : T.equations H₀) (hε : 0 < T.ε) (hc : H₀ ≤ C) :
    T.equations C := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro y hy
  have hs := h.2.2.2.2.2 y hy
  exact ⟨hs.1,hs.2.1.trans (mul_le_mul_of_nonneg_right hc hε.le),hs.2.2⟩

theorem Terminal.factorization.mono (h : T.factorization K μ) (hc : K ≤ C) :
    T.factorization C μ :=
  ⟨h.1,fun t ht x hx i hi j hj =>
    (h.2 t ht x hx i hi j hj).trans
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)⟩

theorem exactBlockFlow (n : ℕ) (M L g : ℝ) (hg : 0 < g) :
    ∀ F > (0 : ℝ), ∃ (C μ : ℝ), 0 < C ∧ 0 < μ ∧ nearZero fun ε =>
      ∀ (G : Groups n) (A P : Path n) (a c b : ℝ),
        separated G A a c b M L g → spectralFrame G A P c b F →
        ∃ K V : Path n,
          let T : Terminal n := ⟨G,A,a,c,b,ε,P,K,V⟩
          T.equations C ∧ T.factorization C μ ∧ T.rowIdentity := by
  intro F _
  obtain ⟨H,hH,hh⟩ := construct_KV n M L g F hg
  obtain ⟨C,hC,hc⟩ := factorization_near n M L g F H hg
  refine ⟨max H C,g/2,hH.trans_le (le_max_left _ _),by positivity,?_⟩
  unfold nearZero at *
  filter_upwards [hh,hc] with ε hh hc
  intro G A P a c b ha hp
  obtain ⟨K,V,hv⟩ := hh G A P a c b ha hp
  let T : Terminal n := ⟨G,A,a,c,b,ε,P,K,V⟩
  obtain ⟨hf,hr⟩ := hc.2.2 T rfl ⟨ha,hp,hv⟩
  exact ⟨K,V,hv.mono hc.1.1 (le_max_left _ _),hf.mono (le_max_right _ _),hr⟩

end Crossing
