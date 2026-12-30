module

public import Proofs.FrontError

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

theorem log_exp_ratio {u v r : ℝ} (hu : 0 < u) (hv : 0 < v) (h₁ : u ≤ v * exp r)
    (h₂ : v ≤ u * exp r) : |log u - log v| ≤ r := by
  have ha := log_le_log hu h₁
  have hb := log_le_log hv h₂
  rw [log_mul hv.ne' (exp_pos _).ne',log_exp] at ha
  rw [log_mul hu.ne' (exp_pos _).ne',log_exp] at hb
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem twoSided.vol [NeZero n] (h : twoSided Z C) (hi : i ≤ n) :
    Crossing.vol i Z ≤ exp (n*C) ∧ Crossing.vol i Z⁻¹ ≤ exp (n*C) := by
  have hp := (norm_nonneg _).trans h.1
  have hm (D : Mat n) (hd : ‖D-1‖ ≤ C) : Crossing.vol i D ≤ exp (n*C) := by
    rw [exp_nat_mul]
    exact volume_at_most hi (one_le_exp hp)
      ((norm_le_norm_sub_add _ 1).trans (by
        rw [norm_one]
        exact (add_le_add_left hd _).trans (add_one_le_exp _)))
  exact ⟨hm _ h.1,hm _ h.2⟩

theorem twoSided.log_prefix [NeZero n] (h : twoSided Z C) {X : Mat n}
    (hz : Z.det ≠ 0) (hx : X.det ≠ 0) (I : Rows n) :
    |Real.log (prefixVolume (X * Z) I) - Real.log (prefixVolume X I)| ≤ n*C := by
  have hh := h.vol (i := I.card) (by simpa using Finset.card_le_univ I)
  have ha := prefix_pos (det_prod hx hz) I
  have hb := prefix_pos hx I
  exact log_exp_ratio ha hb
    ((prefix_right_le ..).trans (mul_le_mul_of_nonneg_left hh.1 hb.le))
    ((prefix_right_ge X hz I).trans (mul_le_mul_of_nonneg_left hh.2 ha.le))

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem Jpos (hx : x ∈ Icc T.c T.b) (i : ℕ) : 0 < T.J i x :=
  prefix_pos (det_star (h.frame.det hx)) _

def Jcost (n : ℕ) (F H : ℝ) := n * (|F| ^ 2 * (2*|H|))

theorem J_error (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2)
    (hx : x ∈ Icc T.c T.b) (i : ℕ) :
    |log (prefixVolume (T.B x)ᴴ (T.G.headRows i)) - log (T.J i x)| ≤
      Jcost n F H₀ * T.ε := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  rw [B,conjTranspose_mul]
  -- Right multiplication after transporting K through P is needed here.
  have hP := det_star (h.frame.det hx)
  have ht : twoSided (1+T.K x)ᴴ (2*(H₀*T.ε)) := by
    rw [conjTranspose_add,conjTranspose_one]
    exact twoSided.small (by rw [Matrix.l2_opNorm_conjTranspose];exact h.Kbound hx) hs
  have hi : ‖(T.P x)ᴴ⁻¹‖ ≤ |F| := by
    rw [← conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose]
    exact (h.frame.invNorm hx).trans (le_abs_self _)
  have hb : ‖(T.P x)ᴴ⁻¹⁻¹‖ ≤ |F| := by
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.l2_opNorm_conjTranspose]
    exact (h.frame.norm hx).trans (le_abs_self _)
  have hh := ht.similar (det_inv hP) hi hb
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP)] at hh
  have hd := det_star (invSmall ((h.Kbound hx).trans hs)).1
  have ha := hh.log_prefix (det_prod (det_prod (det_inv hP) hd) hP) hP (T.G.headRows i)
  rw [← Matrix.mul_assoc (T.P x)ᴴ,Matrix.mul_nonsing_inv_cancel_left _ _
    (isUnit_iff_ne_zero.mpr hP)] at ha
  apply ha.trans
  have hp := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.Kbound hx)) he
  unfold Jcost
  rw [abs_of_nonneg hp]
  exact le_of_eq (by ring)


omit h in
theorem Jcost_nonneg (n : ℕ) (F H : ℝ) : 0 ≤ Jcost n F H := by unfold Jcost;positivity

theorem front_log (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b)
    (hi : i < T.G.count) (hk : 0 < K) (hh : T.controlled o W K) (hq : T.Q o W x ≤ 1)
    (hp : 2 * prefCost n F K * T.Q o W x ≤ 1) :
    |log (vol (T.G.q i) (T.Ux x)) - (log (T.J i x) + log (T.Dvol i x) +
      log (prefixVolume T.X (T.G.headRows i)))| ≤
        2*prefCost n F K*T.Q o W x + Jcost n F H₀ * T.ε := by
  have h₁ := h.prefPos hs hx i
  have hk' : 2 * (prefCost n F K * T.Q o W x * T.pref i x) ≤ T.pref i x := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left h₁.le hp
  have hl := (log_enclosure h₁ hk' (h.prefError he hs hx hi hk hh hq)).2
  rw [← mul_assoc, mul_div_cancel_right₀ _ h₁.ne', ← mul_assoc] at hl
  apply (abs_sub_le _ (log (T.pref i x)) _).trans
  apply add_le_add hl
  have hb := prefix_pos (det_star (h.invertB hs hx)) (T.G.headRows i)
  have hd := h.Dpos i hx
  have hw := prefix_pos (h.invertX hs) (T.G.headRows i)
  rw [pref,log_mul hb.ne' (mul_pos hd hw).ne',log_mul hd.ne' hw.ne',
    ← add_assoc,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact h.J_error he hs hx i

end Terminal.data
end Crossing

