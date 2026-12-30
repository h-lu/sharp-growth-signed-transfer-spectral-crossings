module

public import Proofs.RowPropagation
public import Proofs.Aligned
public import Proofs.Orbit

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

variable {X Y B : Mat n} {u v r q : ℝ}

theorem twoSided.mono (h : twoSided X u) (hu : u ≤ v) : twoSided X v :=
  ⟨h.1.trans hu,h.2.trans hu⟩

theorem twoSided.mul (hx : twoSided X u) (hy : twoSided Y v) :
    twoSided (X*Y) (u+v+u*v) := by
  have h {A B : Mat n} {a b : ℝ} (ha : ‖A-1‖ ≤ a) (hb : ‖B-1‖ ≤ b) :
      ‖A*B-1‖ ≤ a + b + a*b := by
    rw [show A*B-1 = (A-1)+(B-1)+(A-1)*(B-1) by noncomm_ring]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ha hb))
      ((norm_mul_le ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))))
  refine ⟨h hx.1 hy.1,?_⟩
  rw [Matrix.mul_inv_rev,add_comm u v,mul_comm u v]
  exact h hy.2 hx.2

theorem twoSided.small [NeZero n] (h : ‖X‖ ≤ u) (hu : u ≤ 1/2) :
    twoSided (1+X) (2*u) := by
  have hi := invSmall (h.trans hu)
  exact ⟨by rw [add_sub_cancel_left]; linarith [norm_nonneg X],
    hi.2.2.trans (by gcongr)⟩

theorem twoSided.similar (hx : twoSided X u) (hd : B.det ≠ 0)
    (hb : ‖B‖ ≤ K) (hc : ‖B⁻¹‖ ≤ K) :
    twoSided (B*X*B⁻¹) (K^2 * u) := by
  have hk := (norm_nonneg _).trans hb
  have h {Z : Mat n} (hz : ‖Z-1‖ ≤ u) : ‖B*Z*B⁻¹-1‖ ≤ K^2 * u := by
    rw [show B*Z*B⁻¹-1 = B*(Z-1)*B⁻¹ by
      rw [mul_sub,mul_one,sub_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]]
    have hu := (norm_nonneg _).trans hz
    exact (norm_mul_le ..).trans ((mul_le_mul ((norm_mul_le ..).trans
      (mul_le_mul hb hz (norm_nonneg _) hk)) hc (norm_nonneg _) (mul_nonneg hk hu)).trans_eq
        (by ring))
  refine ⟨h hx.1,?_⟩
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),← Matrix.mul_assoc]
  exact h hx.2

theorem ratio_bound [NeZero n] (hY : Y.det ≠ 0) (hz : ‖X*Y⁻¹-1‖ ≤ r)
    (v : Vec n) : ‖act X v‖ ≤ (1+r) * ‖act Y v‖ := by
  have h := norm_act_le (X*Y⁻¹) (act Y v)
  rw [← act_mul, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hY)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ((norm_le_norm_sub_add _ 1).trans ?_) (norm_nonneg _))
  rw [norm_one,add_comm]
  gcongr

theorem twoSided.log [NeZero n] (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (h : twoSided (X*Y⁻¹) r)
    (v : Vec n) (hv : v ≠ 0) :
    |Real.log (‖act X v‖ / ‖act Y v‖)| ≤ Real.log (1+r) := by
  have h₁ := norm_pos_iff.mpr (Spectral.act_nonzero hX hv)
  have h₂ := norm_pos_iff.mpr (Spectral.act_nonzero hY hv)
  have hi := h.2
  rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hY)] at hi
  rw [Real.log_div h₁.ne' h₂.ne',abs_sub_le_iff,← Real.log_div h₁.ne' h₂.ne',
    ← Real.log_div h₂.ne' h₁.ne']
  exact ⟨log_le_log (div_pos h₁ h₂) ((div_le_iff₀ h₂).mpr (ratio_bound hY h.1 v)),
    log_le_log (div_pos h₂ h₁) ((div_le_iff₀ h₁).mpr (ratio_bound hX hi v))⟩


theorem recoveryAt_of_twoSided [NeZero n] (he : 0 < ε) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (h : twoSided (X*Y⁻¹) (C*(ε+q))) :
    recoveryAt X Y ε C q := by
  refine ⟨hY,h,?_⟩
  intro v hv
  rw [abs_mul,abs_of_pos he,show C*ε^2+ε*Real.log (1+C*q) =
    ε*(C*ε+Real.log (1+C*q)) by ring]
  apply mul_le_mul_of_nonneg_left _ he.le
  refine (h.log hX hY v hv).trans ?_
  have hh : 1+C*(ε+q) ≤ (1+C*ε)*(1+C*q) := by
    nlinarith [mul_nonneg (mul_nonneg hc he.le) (mul_nonneg hc hq)]
  apply (log_le_log (by positivity) hh).trans
  rw [log_mul (by positivity) (by positivity)]
  exact add_le_add_left ((log_le_sub_one_of_pos (by positivity : 0 < 1+C*ε)).trans (by linarith)) _

theorem correction_budget {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 < ε) (hq : 0 ≤ q)
    (he' : u*ε ≤ 1) :
    u*ε + v*q + u*ε*(v*q) ≤ (u+2*v)*(ε+q) := by
  have ha := mul_le_mul_of_nonneg_right he' (mul_nonneg hv hq)
  linarith [mul_nonneg hv he.le,mul_nonneg hu hq]

end Crossing

