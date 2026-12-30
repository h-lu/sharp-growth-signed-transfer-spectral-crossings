module

public import Proofs.VolumeBudget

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

namespace Terminal

def controlled (T : Terminal n) (o : Gauge) (W : ℕ → ℝ) (K : ℝ) : Prop :=
  T.G.cuts fun i => quotient T.G T.X i ≤ K * T.load o W i

theorem load_pos (T : Terminal n) (o : Gauge) (W : ℕ → ℝ) (i : ℕ) :
    0 < T.load o W i := exp_pos _

theorem controlled.mono (h : T.controlled o W C) (hc : C ≤ K) : T.controlled o W K :=
  fun _ hi => (h _ hi).trans (mul_le_mul_of_nonneg_right hc (T.load_pos _ _ _).le)

theorem pass.mono (h : T.pass o W C) (hc : C ≤ K) : T.pass o W K :=
  h.imp_right fun ⟨p,hp,h⟩ => ⟨p,hp,h.trans hc⟩

namespace data
variable (h : T.data M L g F H₀)
include h

theorem controlled_selected (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2)
    (hw : T.majorizes W) : T.controlled .selected W (capacity n F L H₀) := by
  intro i hi
  have hh := h.leading_budget he hs hw hi .selected
  rw [h.selected he.1 hs, mul_left_comm] at hh
  exact (div_le_iff₀ (prefix_pos (h.invertX hs) _)).mpr
    (le_of_mul_le_mul_left hh (h.Dpos _ (right_mem_Icc.mpr h.sep.cb.le)))

theorem controlled_small (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2) (hw : T.majorizes W)
    (hq : T.Q o W T.b ≤ 1) (hk : frontCost n F L H₀ * T.Q o W T.b ≤ 1/2) :
    T.controlled o W (2*frontCost n F L H₀) := by
  intro i hi
  have hb := right_mem_Icc.mpr h.sep.cb.le
  have hl := h.leading_budget he hs hw hi o
  have hm := h.leading_estimate he hs hi (W := W) (Or.inr hq)
  have ht := hl.trans (mul_le_mul_of_nonneg_left hm
    (mul_pos (capacity_pos _ _ _ _) (T.load_pos _ _ _)).le)
  let D := T.Dvol i T.b
  let a := frontCost n F L H₀
  let w := prefixVolume T.X (T.G.headRows i)
  let V := vol (T.G.q i) T.X
  have hz : D * V ≤ D * (a * T.load o W i * w +
      (a * (T.load o W i * T.χ i T.b)) * V) := by
    exact ht.trans_eq (by unfold D a w V frontCost;ring)
  have hj := le_of_mul_le_mul_left hz (h.Dpos i hb)
  have hv : 0 ≤ V := norm_nonneg _
  have hu := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (h.load_le he.1 hi hb o W) (frontCost_pos n F L H₀).le).trans hk) hv
  apply (div_le_iff₀ (prefix_pos (h.invertX hs) _)).mpr
  change V ≤ 2*a*T.load o W i*w
  change a * (T.load o W i * T.χ i T.b) * V ≤ 1/2 * V at hu
  linarith

def passSize (n : ℕ) (F L H K : ℝ) :=
  min 1 ((1/2)/frontCost n F L H) / K

omit h in
theorem passSize_pos (n : ℕ) (F L H : ℝ) (hk : 0 < K) : 0 < passSize n F L H K :=
  div_pos (lt_min one_pos (div_pos (by norm_num) (frontCost_pos _ _ _ _))) hk

theorem passed (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2) (hw : T.majorizes W)
    (hK : 0 < K) (hμ : 0 < μ) (hd : T.decay o W K μ) (hh : T.pass o W (passSize n F L H₀ K)) :
    T.controlled o W (max (capacity n F L H₀) (2*frontCost n F L H₀)) := by
  rcases hh with rfl|⟨p,hp,hq⟩
  · exact (h.controlled_selected he hs hw).mono (le_max_left ..)
  have hl := (h.Q_after he.1 hK hμ hd hp (right_mem_Icc.mpr hp.2)).trans
    (mul_le_mul_of_nonneg_left hq hK.le)
  rw [passSize, mul_div_cancel₀ _ hK.ne',le_min_iff] at hl
  exact (h.controlled_small he hs hw hl.1
    ((le_div_iff₀' (frontCost_pos _ _ _ _)).mp hl.2)).mono (le_max_right ..)

end data
end Terminal


open Terminal.data

theorem terminal_control (n : ℕ) (M L g F H₀ : ℝ) :
    ∃ (C μ cₛ : ℝ), 1 ≤ C ∧ 0 < μ ∧ 0 < cₛ ∧ nearZero fun ε =>
      positiveTime ε ∧ H₀*ε ≤ 1/2 ∧
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        T.factorization C μ ∧ T.rowIdentity ∧
        ∀ W, T.majorizes W → ∀ o, T.decay o W C μ ∧
          (T.pass o W cₛ → T.controlled o W C) := by
  by_cases hg : 0 < g
  · obtain ⟨K,hK,hk⟩ := factorization_near n M L g F H₀ hg
    let D := (matrixCost n)^2 * K
    have hd : 0 < D := mul_pos (pow_pos (matrixCost_pos _) _) hK
    let R := max (capacity n F L H₀) (2*frontCost n F L H₀)
    let C := max (max 1 K) (max D R)
    have hμ : 0 < g/2 := half_pos hg
    refine ⟨C,_,_,le_max_of_le_left (le_max_left ..),hμ,passSize_pos n F L H₀ hd,?_⟩
    unfold nearZero at *
    filter_upwards [hk] with ε h
    refine ⟨h.1,h.2.1,?_⟩
    intro T he ht
    obtain ⟨hf,hr⟩ := h.2.2 T he ht
    refine ⟨hf.mono (le_max_of_le_left (le_max_right ..)),hr,?_⟩
    subst ε
    intro W hw o
    have hD := ht.decay hf hK o W
    exact ⟨ht.decay_mono hD (le_max_of_le_right (le_max_left ..)),
      fun hp => (ht.passed h.1 h.2.1 hw hd hμ hD hp).mono
        (le_max_of_le_right (le_max_right ..))⟩
  refine ⟨1,1,1,le_rfl,one_pos,one_pos,?_⟩
  have hh : Tendsto (fun ε => H₀*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using eps_tends.const_mul H₀
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with ε he he' h
  exact ⟨⟨he,he'⟩,h.le,fun _ _ ht => (hg ht.sep.posG).elim⟩

end Crossing

