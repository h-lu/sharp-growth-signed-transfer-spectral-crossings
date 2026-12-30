module

public import Proofs.TerminalDecay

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

theorem volume_at_most (hq : i ≤ n) (hk : 1 ≤ K) (hZ : ‖Z‖ ≤ K) :
    vol i Z ≤ K^n := (vol_le_pow Z hq).trans ((pow_le_pow_left₀
      (norm_nonneg _) hZ _).trans (pow_le_pow_right₀ hk hq))

theorem norm_remainder {G : Groups n} {V X : Mat n} (hg : G.valid) (hi : i < G.last)
    (hV : G.diag V = V) (hv : V.det ≠ 0) (hr : G.ratio V i ≤ 1) :
    vol (G.q i) (V*X) ≤ G.Dvol V i * prefixVolume X (G.headRows i) +
      G.Dvol V i * G.ratio V i * vol (G.q i) X := by
  rw [← (Groups.lower_of_diag hV).prefix,Groups.prefix_front]
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (Groups.remainder hg hi hV hv X hr))

namespace Terminal.data

def frameSize (F : ℝ) := 1 + 2*|F|
def frameVol (n : ℕ) (F : ℝ) := (frameSize F)^n
def capacity (n : ℕ) (F L H : ℝ) := exp (2 * traceCost n F L H) * frameVol n F
def frontCost (n : ℕ) (F L H : ℝ) := capacity n F L H * frameVol n F

theorem frameSize_one (F : ℝ) : 1 ≤ frameSize F := by unfold frameSize; simp
theorem frameVol_one (n : ℕ) (F : ℝ) : 1 ≤ frameVol n F := one_le_pow₀ (frameSize_one _)
theorem frameVol_pos (n : ℕ) (F : ℝ) : 0 < frameVol n F := one_pos.trans_le (frameVol_one n _)
theorem capacity_pos (n : ℕ) (F L H : ℝ) : 0 < capacity n F L H :=
  mul_pos (exp_pos _) (frameVol_pos _ _)
theorem frontCost_pos (n : ℕ) (F L H : ℝ) : 0 < frontCost n F L H :=
  mul_pos (capacity_pos _ _ _ _) (frameVol_pos _ _)

variable (h : T.data M L g F H₀)
include h

theorem B_bound (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    ‖T.B x‖ ≤ frameSize F ∧ ‖(T.B x)⁻¹‖ ≤ frameSize F := by
  have hk := (h.Kbound hx).trans hs
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have hF := (h.frame.norm hx).trans (le_abs_self _)
  have hi := (h.frame.invNorm hx).trans (le_abs_self _)
  have h₁ : ‖1+T.K x‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one];linarith)
  rw [B,Matrix.mul_inv_rev]
  unfold frameSize
  exact ⟨(norm_mul_le _ _).trans ((mul_le_mul hF h₁ (norm_nonneg _) (abs_nonneg _)).trans
    (by linarith)), (norm_mul_le _ _).trans ((mul_le_mul (invSmall hk).2.1 hi (norm_nonneg _)
      (by norm_num)).trans (le_add_of_nonneg_left one_pos.le))⟩

theorem B_vol (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) (hq : i ≤ n) :
    vol i (T.B x) ≤ frameVol n F ∧ vol i (T.B x)⁻¹ ≤ frameVol n F :=
  ⟨volume_at_most hq (frameSize_one _) (h.B_bound hs hx).1,
    volume_at_most hq (frameSize_one _) (h.B_bound hs hx).2⟩

theorem Wpos (hw : T.majorizes W) (hi : i < T.G.last) : 0 < W i :=
  (vol_pos (h.invertUx ⟨h.sep.ac,h.sep.cb.le⟩) (T.G.q_le i)).trans_le (hw _ hi)

theorem measured_pos (o : Gauge) (i : ℕ) : 0 < T.measured o (T.Ux T.b) i := by
  have hb := h.invertUx (right_mem_Icc.mpr h.sep.ab)
  cases o
  · exact vol_pos hb (T.G.q_le i)
  exact prefix_pos (det_prod (det_inv (h.frame.det (right_mem_Icc.mpr h.sep.cb.le))) hb) _

theorem load_eq (he : 0 < T.ε) (hw : T.majorizes W) (hi : i < T.G.last) (o : Gauge) :
    T.load o W i * T.measured o (T.Ux T.b) i =
      exp (S T.A (T.G.q i) T.b T.c / T.ε) * W i := by
  have h₁ := h.Wpos hw hi
  have h₂ := h.measured_pos o i
  rw [load,loss,lossAt,add_div,mul_div_cancel_left₀ _ he.ne',exp_add,
    exp_log (div_pos h₁ h₂),mul_assoc,div_mul_cancel₀ _ h₂.ne']

theorem D_bound (he : positiveTime T.ε) (hi : i < T.G.count) :
    T.Dvol i T.b ≤ exp (2 * traceCost n F L H₀) *
      exp (S T.A (T.G.q i) T.b T.c / T.ε) := by
  have hb := right_mem_Icc.mpr h.sep.cb.le
  rw [←exp_add, ← log_le_iff_le_exp (h.Dpos i hb)]
  have h₁ := (abs_le.mp (h.logD_error he.1 hi hb)).2
  have h₂ := (abs_le.mp (h.leading_bound i (left_mem_Icc.mpr h.sep.cb.le) hb)).1
  linarith [mul_le_of_le_one_right (traceCost_nonneg n F L H₀) he.2.le]


theorem X_bound (hs : H₀*T.ε ≤ 1/2) (hw : T.majorizes W) (hi : i < T.G.last) :
    vol (T.G.q i) T.X ≤ frameVol n F * W i := by
  exact (vol_mul_le _ _ _).trans (mul_le_mul
    (h.B_vol hs (left_mem_Icc.mpr h.sep.cb.le) (T.G.q_le i)).2 (hw _ hi)
    (norm_nonneg _) (frameVol_pos n F).le)

theorem leading_budget (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2)
    (hw : T.majorizes W) (hi : i < T.G.last) (o : Gauge) :
    T.Dvol i T.b * vol (T.G.q i) T.X ≤ capacity n F L H₀ * T.load o W i *
      T.measured o (T.Ux T.b) i := by
  rw [mul_assoc,h.load_eq he.1 hw hi,capacity,mul_mul_mul_comm]
  exact mul_le_mul (h.D_bound he (hi.trans h.sep.groups.last_lt)) (h.X_bound hs hw hi)
    (norm_nonneg _) (by positivity)

theorem leading_estimate (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2) (hi : i < T.G.last)
    (ho : o = .selected ∨ T.Q o W T.b ≤ 1) :
    T.measured o (T.Ux T.b) i ≤ frameVol n F * (T.Dvol i T.b *
      (prefixVolume T.X (T.G.headRows i) + T.χ i T.b * vol (T.G.q i) T.X)) := by
  have hb := right_mem_Icc.mpr h.sep.cb.le
  rcases o with _|_
  · have hr := (h.chi_le he.1 hi hb .largest W).trans (ho.resolve_left (by decide))
    rw [measured,h.factor he.1 hs hb,mul_assoc,mul_add (T.Dvol i T.b),
      ← mul_assoc (T.Dvol i T.b) (T.χ i T.b)]
    exact (vol_mul_le _ _ _).trans (mul_le_mul (h.B_vol hs hb (T.G.q_le i)).1
      (norm_remainder h.sep.groups hi (h.Vdiag hb) (h.Vdet hb) hr)
      (norm_nonneg _) (frameVol_pos _ _).le)
  rw [h.selected he.1 hs]
  apply le_trans _ (le_mul_of_one_le_left _ (frameVol_one _ _))
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (h.chiPos hi hb).le (norm_nonneg _))) (h.Dpos i hb).le
  exact mul_nonneg (h.Dpos i hb).le (add_nonneg (prefix_pos (h.invertX hs) _).le
    (mul_nonneg (h.chiPos hi hb).le (norm_nonneg _)))

end Terminal.data
end Crossing

