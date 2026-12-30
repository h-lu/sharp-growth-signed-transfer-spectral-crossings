module

public import Proofs.PulseHit
public import Proofs.SharpAdvance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace PulseReturn
open Examples Perron Border Real
variable {r : ℕ} {u : ℝ → ℝ} {ε d a b x t p q l m δ C c γ α : ℝ} {A : Path (r+1)}

variable {F : Path r} {M K H L E C₁ z : ℝ}

set_option maxHeartbeats 900000 in
theorem effect [NeZero r] (hp : p ∈ Ioo (0:ℝ) 1) (hu : pulse r u)
    (hα : α = pulseAverage r u) (hγ : γ = pulseRate r u)
    (hh : H = (γ-α)*p/8)
    (hM : 0 < M) (hC₁ : M+4 ≤ C₁) (hE : E = C₁+M)
    (hc : 0 < c) (hcH : c ≤ H/2) (hcE : c ≤ exp (-(C₁+M)))
    (hCH : 5*H ≤ C) (hCE : E ≤ C)
    (he : 0 < ε) (hd : 0 < d) (hds : d = pulseScale r ε)
    (hl : l = p-(γ+α)*d*p/2) (hq : q = 3*p+γ*d*p+C₁*ε)
    (hl0 : 0 < l) (hk : l+ε+K*d+c ≤ 1) (hε : E*ε ≤ H*d/2)
    (hc1 : p+2*(H*d) ≤ 1)
    (hb : ∀ t, ‖slowBlock r u ε t‖ ≤ 1 ∧ alpha (slowBlock r u ε t) 0 ≤ 1/2)
    (hy : |level (slowBlock r u ε) ε 0 (coord r 0) p - γ*d*p| ≤ M*ε)
    (hS : |S (slowBlock r u ε) 1 p 0 - α*d*p| ≤ M*ε)
    (hf : ‖U (slowBlock r u ε) ε 1 0‖ ≤ exp (K*d/ε))
    (h : pathData A u q l ε) (hr : cs 0 1 C (-1) 1 A) :
    pulseEffect r u p C₁ ε c C A := by
  let T := experiment A ε
  let v := coord (r+1) 0
  let z := (q+l)/4
  have hI : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.le⟩
  have hB := fun t => (hb t).1
  have hH : 0 < H := by linarith only [hcH,hc]
  have hhd := mul_pos hH hd
  have hCE' : 0 ≤ C₁ ∧ C₁ ≤ E := by constructor <;> linarith only [hM,hC₁,hE]
  have heE := mul_le_mul_of_nonneg_right hCE'.2 he.le
  have he0 := mul_nonneg hCE'.1 he.le
  have hEC := mul_le_mul_of_nonneg_right hCE he.le
  have hpos : 1 ≤ C := by linarith only [hCE,hC₁,hM,hE]
  have h1 : ε ≤ C*ε := le_mul_of_one_le_left he.le hpos
  have hqe : q+l = 4*p+4*(H*d)+C₁*ε := by rw [hq,hl,hh];ring
  have hze : z = p+H*d+C₁*ε/4 := by unfold z;rw [hqe];ring
  have hz : z ∈ Icc p 1 :=
    ⟨by linarith only [hze,hhd,he0],by linarith only [hze,hhd,heE,hε,hc1]⟩
  have hgap : l = p-α*d*p-4*(H*d) := by rw [hl,hh];ring
  have hgl : p-l ≤ γ*d*p := by linarith only [hqe,hq,hhd]
  have hR := h.at_p hI he hu hM hC₁ hq hgl hy
  have hs : level A ε (-1) v p ∈ Ico (-E*ε) 0 := by rw [hE];exact hR.2
  have hloss : |T.loss .largest (actualCap T) 0 - l| ≤ ε :=
    h.loss he hl0.le hB hf (by linarith only [hk,he,hc])
  have hQ := h.Q he hl0.le hB hf hc hk
  have hspec := fun t (ht : t ∈ Icc (0:ℝ) 1) => h.spectrum hB ht
  have hMε : (M+1)*ε ≤ E*ε :=
    mul_le_mul_of_nonneg_right (by linarith only [hM,hC₁,hE]) he.le
  have hgp : |T.gaps 0 p - T.loss .largest (actualCap T) 0 - 4*(H*d)| ≤ (M+1)*ε := by
    have ha : T.gaps 0 p = p - S (slowBlock r u ε) 1 p 0 := h.gaps hu hB hI
    have ha' := abs_le.mp hloss
    have hh' := abs_le.mp hS
    exact abs_le.mpr ⟨by linarith only [ha,ha',hh',hgap],by linarith only [ha,ha',hh',hgap]⟩
  have hgp' : 0 < T.gaps 0 p - T.loss .largest (actualCap T) 0 := by
    linarith only [(abs_le.mp hgp).1,hMε,hε,hhd]
  have hye : ‖act (T.Y z) v‖ = 1 := by
    rw [show ‖act (T.Y z) v‖ = _ from h.pred (show z ∈ Icc (0:ℝ) 1 from
      ⟨hp.1.le.trans hz.1,hz.2⟩),show 4*z-q-l = 0 by unfold z;ring,zero_div,exp_zero]
  have hr' := log_discrepancy h hI he hd hqe hε hCE' hcH hCH hc hs
  obtain ⟨x,hx,hhit⟩ := first_near h.1 hI he (fun y hy => (hspec y hy).2.2) hs
    (by linarith only [hc1,hε,hhd])
  have hdif := time_difference he hd hze hε hCE' hcH hCH hc hCE hx
  dsimp only [pulseEffect]
  rw [← hds,← hγ,← hα,← hl,← hq,show (γ-α)*d*p/2 = 4*(H*d) by rw [hh];ring,
    show (γ-α)*d*p/8 = H*d by rw [hh];ring]
  refine ⟨h.1,hr,?_,hloss.trans h1,hQ,hgp',hgp.trans (hMε.trans hEC),hz,hye,?_,
    ⟨hcE.trans hR.1.1,hR.1.2⟩,hr',x,hhit,hdif⟩
  · intro t ht
    rw [matrix_eq,matrix_eq]
    refine ⟨(h.2 t ht).1,(h.2 t ht).2,h.Y ht,?_,(hspec t ht).2.2⟩
    change 1/2 ≤ gap (twoGroups (r+1)) A 0 t
    rw [(hspec t ht).2.1,sigma_one]
    linarith only [(hb t).2]
  · change |z-p-H*d| ≤ _
    exact abs_le.mpr ⟨by linarith only [hze,he0,h1,he],by linarith only [hze,heE,hEC,h1,he]⟩


end PulseReturn

open Examples PulseReturn

set_option maxHeartbeats 650000 in
theorem pulseReturn (r : ℕ) (p : ℝ) (hr : 2 ≤ r) (hp : p ∈ Ioo 0 1) :
    (∃ u, pulse r u) ∧ ∀ u, pulse r u →
      pulseAverage r u < pulseRate r u ∧
      ∃ B > (0 : ℝ), ∀ C₁ ≥ B, ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ nearZero fun ε =>
        let d := pulseScale r ε
        let F := slowBlock r u ε
        (∀ x ∈ Icc (0 : ℝ) 1,
          |level F ε 0 (coord r 0) x - pulseRate r u*d*x| ≤ C*ε ∧
          |S F 1 x 0 - pulseAverage r u*d*x| ≤ C*ε) ∧
        ∃ A, pulseEffect r u p C₁ ε c C A := by
  let _ : NeZero r := ⟨by omega⟩
  refine ⟨Pulses.exists_pulse r hr,?_⟩
  intro u hu
  let γ := pulseRate r u
  let α := pulseAverage r u
  let H := (γ-α)*p/8
  have hp0 := hp.1
  have hp1 := hp.2
  obtain ⟨ha,hg⟩ := Sharp.pulse_gap hr hu
  have hga : α < γ := Sharp.gap_pos hr ha (sub_pos.mpr hg)
  have hH : 0 < H := div_pos (mul_pos (sub_pos.mpr hga) hp0) (by norm_num)
  obtain ⟨M,K,hM,hK,hm⟩ := estimates hr hu
  obtain ⟨L,hL,hl⟩ := path_exists hr hu hp0 4
  refine ⟨hga,M+4,by positivity,?_⟩
  intro C₁ hC₁
  let E := C₁+M
  let c := min (Real.exp (-E)) (min (H/2) ((1-p)/2))
  let C := L+E+5*H
  have hE : 0 < E := by unfold E;linarith
  have hc : 0 < c := by
    have := sub_pos.mpr hp1
    unfold c;positivity
  have hcH := (min_le_right (Real.exp (-E)) _).trans (min_le_left (H/2) ((1-p)/2))
  have hcp := (min_le_right (Real.exp (-E)) _).trans (min_le_right (H/2) ((1-p)/2))
  have hC : 0 < C := by unfold C;positivity
  have hMC : M ≤ C := by unfold C E;linarith
  have hLC : L ≤ C := by unfold C;linarith
  have hEC : E ≤ C := by unfold C;linarith
  have hHC : 5*H ≤ C := by unfold C;linarith
  let f := pulseScale r
  have hd : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [f,funext (pulse_scale hr)] using scale_tends (m := r) (by omega) zero_lt_one
  let q := fun ε => 3*p + γ*f ε*p+C₁*ε
  let l := fun ε => p-(γ+α)*f ε*p/2
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (3*p)) := by
    simpa [q] using (((hd.const_mul γ).mul_const p).const_add (3*p)).add (eps_tends.const_mul C₁)
  have hg' : Tendsto l (𝓝[>] 0) (𝓝 p) := by
    simpa [l] using ((((hd.const_mul (γ+α)).mul_const p).div_const 2).const_sub p)
  have hk : Tendsto (fun ε => l ε + ε + K*f ε + c) (𝓝[>] 0) (𝓝 (p+c)) := by
    simpa using (((hg'.add eps_tends).add (hd.const_mul K)).add_const c)
  have h1 : Tendsto (fun ε => p+2*(H*f ε)) (𝓝[>] 0) (𝓝 p) := by
    simpa using (((hd.const_mul H).const_mul 2).const_add p)
  refine ⟨c,C,hc,hC,?_⟩
  unfold nearZero at *
  filter_upwards [near_pos,hm,hl,slow_small hr hu,
    hq.eventually_const_lt (show p < 3*p by linarith),
    hq.eventually_lt_const (show 3*p < 4 by linarith),
    hg'.eventually_const_lt hp0,hg'.eventually_lt_const (show p < 4 by linarith),
    hk.eventually_lt_const (show p+c < 1 by change c ≤ _ at hcp;linarith),
    h1.eventually_lt_const hp1,Sharp.eps_small hr zero_lt_one (2*E) hH]
    with ε he hm hl hb hq1 hq2 hl1 hl2 hke h1e hε
  obtain ⟨A,hA,hr'⟩ := hl (q ε) ⟨hq1.le,hq2.le⟩ (l ε) ⟨hl1,hl2.le⟩
  have hdp : 0 < f ε := by unfold f;rw [pulse_scale hr];exact scale_pos _ _ he
  have hε' : E*ε ≤ H*f ε/2 := by unfold f;rw [pulse_scale hr];linarith only [hε]
  have hs := hm.1 p ⟨hp0.le,hp1.le⟩
  refine ⟨fun x hx => ⟨((hm.1 x hx).1).trans (mul_le_mul_of_nonneg_right hMC he.le),
    ((hm.1 x hx).2).trans (mul_le_mul_of_nonneg_right hMC he.le)⟩,A,?_⟩
  exact effect hp hu (α := α) (γ := γ) rfl rfl rfl hM hC₁ rfl hc hcH
    (min_le_left _ _) hHC hEC he hdp rfl rfl rfl hl1 hke.le hε' h1e.le hb hs.1 hs.2 hm.2
    hA (hr'.mono hLC)

end Crossing
