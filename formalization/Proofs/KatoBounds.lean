module

public import Proofs.DriverBounds
public import Proofs.Real

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
open Volterra
variable {n : ℕ} {ι : Type} [DecidableEq ι] {J : Finset ι}
  {Q : ι → Mat n → Mat n} {i j : ι} {a b c g x t M L F K M₂ : ℝ}
  {S : Set (Mat n)} {A P B : Path n} {Y X : Mat n}


open Real
omit [DecidableEq ι] in
theorem flow_norm (hcb : c ≤ b) (hc : ContinuousOn B (Icc c b)) (hL : b-c ≤ L)
    (hk : 0 ≤ K) (hB : ∀ y ∈ Icc c b, ‖B y‖ ≤ K) (hx : x ∈ Icc c b) (ht : t ∈ Icc c b) :
    ‖U B 1 x t‖ ≤ exp (K*L) := by
  apply norm_matrix_bound _ (exp_pos _).le
  intro v
  change ‖act _ v‖ ≤ _
  by_cases hv : v = 0
  · simp [hv]
  have hi : IntegrableOn B (Icc c b) := hc.integrableOn_Icc
  have hl := level_bound hcb hi ht hv zero_lt_one hB ht hx
  simp only [level,radius,U_aa,act_one, one_mul] at hl
  have hp := radius_pos hcb hi ht hx hv 1
  apply (log_le_log_iff hp (mul_pos (exp_pos _) (norm_pos_iff.mpr hv))).mp
  rw [log_mul (exp_pos _).ne' (norm_pos_iff.mpr hv).ne',log_exp, ← sub_le_iff_le_add]
  exact (abs_le.mp hl).2.trans (mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.mpr ⟨(sub_le_sub hx.2 ht.1).trans hL,(sub_le_sub ht.2 hx.1).trans hL⟩) hk)

def moved (B : Path n) (c : ℝ) (X : Mat n) : Path n := fun y => U B 1 y c * X

theorem moved_deriv (hcb : c < b) (hc : ContinuousOn B (Icc c b)) (X : Mat n)
    (hx : x ∈ Icc c b) :
    HasDerivWithinAt (moved B c X) (B x * moved B c X x) (Icc c b) x := by
  simpa only [moved, inv_one, one_smul, mul_assoc] using!
    (deriv_U hcb.le hc (left_mem_Icc.mpr hcb.le) hx 1).mul_const X

def bounded (P : Path n) (c b F : ℝ) : Prop :=
  ContDiffOn ℝ 1 P (Icc c b) ∧ ∀ x ∈ Icc c b, (P x).det ≠ 0 ∧
    ‖P x‖ ≤ F ∧ ‖(P x)⁻¹‖ ≤ F ∧ ‖diffAt P c b x‖ ≤ F

def cost (K L F : ℝ) := (1+K+K*K)*(Real.exp (K*L)*F)

theorem cost_pos (hk : 0 < K) (hF : 0 < F) (L : ℝ) : 0 < cost K L F := by unfold cost; positivity

theorem moved_bound (hcb : c < b) (hc : ContinuousOn B (Icc c b)) (hL : b-c ≤ L)
    (hk : 0 < K) (hB : ∀ y ∈ Icc c b, ‖B y‖ ≤ K)
    (hF : 0 < F) (hd : X.det ≠ 0) (hX : ‖X‖ ≤ F) (hi : ‖X⁻¹‖ ≤ F) :
    bounded (moved B c X) c b (cost K L F) ∧
    (ContDiffOn ℝ 1 B (Icc c b) → (∀ y ∈ Icc c b, ‖diffAt B c b y‖ ≤ K) →
      second (moved B c X) c b (cost K L F)) := by
  let R := exp (K*L)*F
  have hr : 0 < R := by unfold R; positivity
  let P := moved B c X
  have h₁ := left_mem_Icc.mpr hcb.le
  have hp : ContDiffOn ℝ 1 P (Icc c b) :=
    (smooth_U hcb hc h₁ 1).mul contDiffOn_const
  have hq : ∀ y ∈ Icc c b, ‖P y‖ ≤ R := fun y hy =>
    (norm_mul_le _ _).trans (mul_le_mul (flow_norm hcb.le hc hL hk.le hB hy h₁)
      hX (norm_nonneg _) (exp_pos _).le)
  have he : ∀ y ∈ Icc c b, diffAt P c b y = B y * P y :=
    fun y hy => (moved_deriv hcb hc X hy).derivWithin (uniqueDiffOn_Icc hcb y hy)
  have hc' : cost K L F = R + K*R + K*(K*R) := by unfold cost R;ring
  have hR : R ≤ cost K L F := by
    rw [hc']
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  constructor
  · refine ⟨hp,?_⟩
    intro y hy
    have hh := U_mul_reverse hcb.le (cont_int hc hcb.le) (iw h₁) (iw hy) 1
    refine ⟨?_,(hq y hy).trans hR,?_,?_⟩
    · rw [moved,Matrix.det_mul]
      exact mul_ne_zero (Matrix.det_ne_zero_of_right_inverse hh) hd
    · rw [moved,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv hh]
      apply le_trans _ hR
      unfold R
      rw [mul_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul hi (flow_norm hcb.le hc hL hk.le hB h₁ hy)
        (norm_nonneg _) hF.le)
    · rw [show diffAt (moved B c X) c b y = _ from he y hy]
      exact ((norm_mul_le _ _).trans (mul_le_mul (hB _ hy) (hq y hy) (norm_nonneg _) hk.le)).trans
        (by rw [hc']; linarith [show 0 ≤ K*(K*R) by positivity])
  intro hs hb
  constructor
  · exact (two_iff hcb).mpr ⟨hp.differentiableOn one_ne_zero,
      (hs.mul hp).congr (fun y hy => he y hy)⟩
  intro y hy
  have hdB := (hs.differentiableOn one_ne_zero _ hy).hasDerivWithinAt
  have h := hdB.mul (moved_deriv hcb hc X hy)
  have hh : HasDerivWithinAt (derivWithin P (Icc c b))
      (diffAt B c b y * P y + B y * (B y * P y)) (Icc c b) y := h.congr he (he y hy)
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one,
    hh.derivWithin (uniqueDiffOn_Icc hcb y hy),hc']
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact ((norm_mul_le _ _).trans
      (mul_le_mul (hb _ hy) (hq y hy) (norm_nonneg _) hk.le)).trans (le_add_of_nonneg_left hr.le)
  exact (norm_mul_le _ _).trans (mul_le_mul (hB _ hy)
    ((norm_mul_le _ _).trans (mul_le_mul (hB _ hy) (hq _ hy) (norm_nonneg _) hk.le))
    (norm_nonneg _) hk.le)


theorem moved_aligned {D : ι → Mat n} (hcb : c < b)
    (ha : ContDiffOn ℝ 1 A (Icc c b))
    (hq : ∀ y ∈ Icc c b, splitting J Q (A y)) (hx : x ∈ Icc c b)
    (hd : ∀ i ∈ J, Q i (A c) * X = X * D i) (hi : i ∈ J) :
    Q i (A x) * moved (driver J Q A c b) c X x =
      moved (driver J Q A c b) c X x * D i := by
  rw [moved,←mul_assoc,transport hcb ha hq hx hi,mul_assoc,hd i hi,mul_assoc]

theorem transport_real [Fintype ι] (e : Equiv.Perm ι) (hcb : c < b)
    (ha : ContDiffOn ℝ 1 A (Icc c b))
    (hq : ∀ y ∈ Icc c b, splitting Finset.univ Q (A y))
    (hr : ∀ i y, y ∈ Icc c b → conjugate n (Q i (A y)) = Q (e i) (A y))
    (hx : x ∈ Icc c b) :
    realMat (U (driver Finset.univ Q A c b) 1 x c) := by
  apply U_real hcb.le (cont_int (driver_cont hcb ha hq) hcb.le)
    (iw (left_mem_Icc.mpr hcb.le)) (iw hx)
  intro y hy
  rw [← conjugate_fixed]
  simp only [driver,Function.comp_apply,generator,map_sum,conjugate_mul]
  apply Finset.sum_equiv e (by simp)
  intro i hi
  have dh := (conjugate n).hasFDerivAt.comp_hasDerivWithinAt y (speed_deriv ha hy (hq y hy) hi)
  have hh : ∀ t ∈ Icc c b, (Q (e i) ∘ A) t = (conjugate n ∘ Q i ∘ A) t :=
    fun t ht => (hr i _ ht).symm
  have hu := uniqueDiffOn_Icc hcb y hy
  have he := ((dh.congr hh (hh y hy)).derivWithin hu).symm.trans
    ((speed_deriv ha hy (hq y hy) (Finset.mem_univ (e i))).derivWithin hu)
  exact congrArg₂ (· * ·) he (hr i y hy)

end Spectral
end Crossing

