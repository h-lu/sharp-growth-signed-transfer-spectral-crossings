module

public import Proofs.LoopRoots

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {A Y B : Path n} {ε a b x : ℝ}

theorem deriv_U_every (h : Continuous A) (ε x a : ℝ) :
    HasDerivAt (fun t => U A ε t a) (ε⁻¹ • (A x * U A ε x a)) x := by
  let l := min a x - 1
  let r := max a x + 1
  have hal : l < a := by unfold l; linarith [min_le_left a x]
  have har : a < r := by unfold r; linarith [le_max_left a x]
  have hxl : l < x := by unfold l; linarith [min_le_right a x]
  have hxr : x < r := by unfold r; linarith [le_max_right a x]
  exact (deriv_U (hal.trans har).le h.continuousOn ⟨hal.le,har.le⟩
    ⟨hxl.le,hxr.le⟩ ε).hasDerivAt (Icc_mem_nhds hxl hxr)

theorem U_aa (A : Path n) (ε a : ℝ) : U A ε a a = 1 :=
  Volterra.U_self (IntervalIntegrable.refl (f := A) (a := a)) left_mem_uIcc ε

theorem evol_classical (h : Continuous A)
    (hd : ∀ x, HasDerivAt Y (ε⁻¹ • (A x * Y x)) x) (a b : ℝ) :
    Evolves A ε a b Y := by
  have hc : Continuous Y := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h1 : ContDiff ℝ 1 Y := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,?_⟩
    rw [show deriv Y = _ from funext (fun x => (hd x).deriv)]
    exact (h.mul hc).const_smul ε⁻¹
  exact ⟨ac_smooth h1 LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
    Eventually.of_forall hd⟩

theorem U_classical (h : Continuous A)
    (hd : ∀ x, HasDerivAt Y (ε⁻¹ • (A x * Y x)) x) (x a : ℝ) :
    U A ε x a * Y a = Y x := by
  have hi := h.intervalIntegrable (μ := volume) (min x a) (max x a)
  have hab := min_le_max (a := x) (b := a)
  have ha : a ∈ uIcc (min x a) (max x a) := by
    rw [uIcc_of_le hab]; exact ⟨min_le_right _ _,le_max_right _ _⟩
  have hx : x ∈ uIcc (min x a) (max x a) := by
    rw [uIcc_of_le hab]; exact ⟨min_le_left _ _,le_max_left _ _⟩
  apply ((evolves_U hab hi ha ε).mul_const _).unique (evol_classical h hd _ _) hab hi ha _ hx
  rw [U_aa,one_mul]

theorem U_intertwine (hA : Continuous A) (hB : Continuous B) {Q V : Path n}
    (hq : ∀ x, HasDerivAt Q (V x) x)
    (he : ∀ x, ε⁻¹ • (A x * Q x) = V x + ε⁻¹ • (Q x * B x)) (x a : ℝ) :
    U A ε x a * Q a = Q x * U B ε x a := by
  let Y := fun t => Q t * U B ε t a
  have hd : ∀ t, HasDerivAt Y (ε⁻¹ • (A t * Y t)) t := by
    intro t
    unfold Y
    rw [← mul_assoc,← smul_mul_assoc,he,add_mul,smul_mul_assoc,mul_assoc,
      ← mul_smul_comm]
    exact (hq t).mul (deriv_U_every hB ε t a)
  simpa [Y,U_aa] using U_classical hA hd x a

def drift (A : Path n) (K : ℝ) : Path n := fun x => (K*x) • (1 : Mat n) + A x

theorem drift_cont (h : Continuous A) (K : ℝ) : Continuous (drift A K) :=
  ((continuous_const.mul continuous_id).smul continuous_const).add h

theorem drift_U (h : Continuous A) (K ε x a : ℝ) :
    U (drift A K) ε x a = Real.exp (K*(x^2-a^2)/2/ε) • U A ε x a := by
  let f := fun t => K*(t^2-a^2)/2/ε
  let Q := fun t => Real.exp (f t) • (1 : Mat n)
  let V := fun t => (Real.exp (f t) * (K*t/ε)) • (1 : Mat n)
  have hq (t) : HasDerivAt Q (V t) t := by
    have hd : HasDerivAt f (K*t/ε) t := by
      convert (((((hasDerivAt_id' t).pow 2).sub_const (a^2)).const_mul K).div_const 2).div_const ε using 1
      ring
    exact hd.exp.smul_const _
  have he (t) : ε⁻¹ • (drift A K t * Q t) = V t + ε⁻¹ • (Q t * A t) := by
    simp only [Q,drift,V,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_add,smul_smul]
    congr 2
    ring
  simpa [Q, f,smul_mul_assoc] using U_intertwine (drift_cont h K) h hq he x a


theorem drift_level (h : Continuous A) (K ε x a : ℝ) (he : 0 < ε)
    {v : Vec n} (hv : v ≠ 0) (hx : a ≤ x) :
    level (drift A K) ε a v x = K*(x^2-a^2)/2 + level A ε a v x := by
  have hp := radius_pos hx (h.integrableOn_Icc) (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hv ε
  unfold radius at hp
  unfold level radius
  rw [drift_U h,smul_act,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  field_simp

theorem drift_S [NeZero n] (h : Continuous A) (K x a : ℝ) :
    S (drift A K) 1 x a = K*(x^2-a^2)/2 + S A 1 x a := by
  have he (t : ℝ) : sigma 1 (drift A K t) = K*t + sigma 1 (A t) := by
    rw [sigma_one,sigma_one,drift,alpha_translate]
  unfold S
  simp_rw [he]
  rw [intervalIntegral.integral_add (g := fun t => sigma 1 (A t)) (f := fun t => K*t) ((continuous_const.mul continuous_id').intervalIntegrable a x)
      (((continuous_sigma n 1).comp h).intervalIntegrable a x),
    intervalIntegral.integral_const_mul,integral_id]
  ring

end Crossing
