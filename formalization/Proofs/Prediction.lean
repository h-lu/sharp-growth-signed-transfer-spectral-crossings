module

public import Proofs.Quadrature
public import Proofs.Transverse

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
variable {l j₁ j₂ : Fin n}
open BlockFlows

theorem act_difference_le {X Y : Mat n} (hy : Y.det ≠ 0)
    (hh : ‖X*Y⁻¹-1‖ ≤ r) (v : Vec n) : ‖act X v - act Y v‖ ≤ r * ‖act Y v‖ := by
  have h := (norm_act_le (X*Y⁻¹-1) (act Y v)).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  change ‖applyVector (act Y v) _‖ ≤ _ at h
  rw [map_sub] at h
  change ‖act (X*Y⁻¹) (act Y v) - act 1 (act Y v)‖ ≤ _ at h
  rwa [act_one,← act_mul,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hy)] at h

namespace Terminal

def predicts (T : Terminal n) (Y : Path n) (p D : ℝ) :=
  ∀ x ∈ Icc p T.b, (Y x).det ≠ 0 ∧ twoSided (T.Ux x * (Y x)⁻¹) (D*T.ε)

theorem predicts.mono {Y : Path n} (h : T.predicts Y p D) (he : 0 < T.ε) (hc : D ≤ C) :
    T.predicts Y p C :=
  fun _ hx => ⟨(h _ hx).1,(h _ hx).2.mono (mul_le_mul_of_nonneg_right hc he.le)⟩

def returnCost (D M κ K : ℝ) :=
  max (max D (D/κ)) (max (K*D/κ) (2*M*D/κ + 2*D))

theorem returnCost_ge (D M κ K : ℝ) : D ≤ returnCost D M κ K :=
  le_max_of_le_left (le_max_left ..)

namespace data
variable (h : T.data M L g F H₀) {Y : Path n}
include h

theorem predicted_log (he : 0 < T.ε) (hd : 0 < D) (hp : p ∈ Icc T.c T.b)
    (hh : T.predicts Y p D) (hx : x ∈ Icc p T.b) {v : Vec n} (hv : v ≠ 0) :
    |T.ε * log (‖act (T.Ux x) v‖ / ‖act (Y x) v‖)| ≤ D*T.ε^2 := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have hu := h.invertUx (x := x) ⟨(h.sep.ac.trans hp.1).trans hx.1,hx.2⟩
  have hY := hh _ hx
  have hr := recoveryAt_of_twoSided he (le_refl (0:ℝ)) hd.le hu hY.1
    (by simpa only [add_zero] using hY.2)
  simpa using hr.2.2 v hv

theorem true_return (he : 0 < T.ε) (hd : 0 < D) (hp : p ∈ Icc T.c T.b)
    (hh : T.predicts Y p D) (hc : returnCost D M κ K ≤ C) (hκ : 0 < κ) :
    T.predictedReturn Y p κ K C := by
  intro v a₀ k hk ho z hz hY
  have hv := ho.1.nonzero
  have hD := (returnCost_ge ..).trans hc
  have hdist := act_difference_le (hh _ hz).1 (hh _ hz).2.1 v
  have hdist' := hdist
  rw [hY,mul_one] at hdist
  have hl := h.predicted_log he hd hp hh hz hv
  rw [hY,div_one] at hl
  change |level T.A T.ε T.a v z| ≤ _ at hl
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _)),
    hdist.trans (mul_le_mul_of_nonneg_right hD he.le),?_⟩
  intro hex
  have hM : ∀ y ∈ Icc p T.b, ‖T.A y‖ ≤ M :=
    fun _ hy => h.sep.reg.bound _ ⟨hp.1.trans hy.1,hy.2⟩
  obtain ⟨hex',hb⟩ := (transverseHit T.A T.ε T.a a₀ p T.b M κ K v k he h.sep.int hM hk ho).2.2
    z hz _ hl
  obtain ⟨xe,hxe⟩ := hex.elim id fun ht => hex' (by
    have hl' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg T.ε)) hκ.le
    exact ⟨(add_le_add_right hl' _).trans ht.1,ht.2.trans (sub_le_sub_left hl' _)⟩)
  obtain ⟨hd₁,hd₂,hd₃⟩ := hb xe hxe
  have h₁ : D/κ ≤ C := le_trans (le_max_of_le_left (le_max_right ..)) hc
  have h₂ : K*D/κ ≤ C := le_trans (le_max_of_le_right (le_max_left ..)) hc
  have h₃ : 2*M*D/κ + 2*D ≤ C := le_trans (le_max_of_le_right (le_max_right ..)) hc
  refine ⟨xe,hxe,hd₁.trans ?_,hd₂.trans ?_,?_⟩
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  · exact (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_right h₂ he.le)
  have hy := Spectral.act_nonzero (hh _ hz).1 hv
  have hu := Spectral.act_nonzero (h.invertUx ⟨(h.sep.ac.trans hp.1).trans hz.1,hz.2⟩) hv
  have hd' := unit_distance hu hy hdist'
  rw [show unit (act (Y z) v) = act (Y z) v by rw [unit,hY,inv_one,one_smul]] at hd'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (direction T.A T.ε T.a v z) _).trans
  apply (add_le_add hd₃ hd').trans
  exact (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_right h₃ he.le)

end data
end Terminal
end Crossing

