module

public import Proofs.PulseBlock
public import Proofs.ShearProfile

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace PulseReturn
open Examples Perron Border Real
variable {r : ℕ} {u : ℝ → ℝ} {ε d a b x t p q l m δ C c γ α : ℝ} {A : Path (r+1)}

open Shear
variable {F : Path r}

def drift (q x : ℝ) := -q*(x+1)+(3+q)*ramp x
def speed (q x : ℝ) := -q+(3+q)*deriv ramp x

def liftField (F : Path r) (q l ε x : ℝ) : Mat (r+1) :=
  speed q x • (1:Mat (r+1)) + lower (split' l x)
    ((ε*deriv insert x) • coord r 0) (deriv ramp x • F (ramp x))

def gate (F : Path r) (l ε x : ℝ) : Mat (r+1) :=
  let W := U F ε (ramp x) 0
  lower (exp (split l x/ε)) (insert x • act W (coord r 0)) W

def liftFlow (F : Path r) (q l ε x : ℝ) : Mat (r+1) :=
  exp (drift q x/ε) • gate F l ε x

theorem drift_deriv (q x : ℝ) : HasDerivAt (drift q) (speed q x) x := by
  have h := (contDiff_infty_iff_deriv.mp ramp_smooth).1 x
  simpa only [mul_one] using!
    ((((hasDerivAt_id' x).add_const 1).const_mul (-q)).add (h.hasDerivAt.const_mul (3+q)))

theorem gate_deriv (hc : Continuous F) (he : 0 < ε) (l x : ℝ) :
    HasDerivAt (gate F l ε)
      (ε⁻¹ • (lower (split' l x) ((ε*deriv insert x) • coord r 0)
        (deriv ramp x • F (ramp x)) * gate F l ε x)) x := by
  have h1 := ((split_deriv l x).div_const ε).exp
  have h2 := ((contDiff_infty_iff_deriv.mp insert_smooth).1 x).hasDerivAt
  have h3 := (deriv_U_every hc ε (ramp x) 0).scomp x
    ((contDiff_infty_iff_deriv.mp ramp_smooth).1 x).hasDerivAt
  have h4 := (applyVector (ι := Fin r) (coord r 0)).hasFDerivAt.comp_hasDerivAt x h3
  convert lower_deriv h1 (h2.smul h4) h3 using 1
  · rfl
  rw [gate,lower_mul,lower_smul]
  have hv (B : Mat r) : applyVector (coord r 0) B = act B (coord r 0) := rfl
  simp only [Function.comp_apply,hv,Complex.coe_smul]
  congr 1
  · simp [Complex.real_smul,div_eq_mul_inv];ring
  · rw [smul_add,add_comm,smul_act,act_real_smul]
    congr 1
    · simp only [smul_act,act_mul,smul_smul]
      ring_nf
    · rcases lt_or_ge (-(3/4)) x with hx | hx
      · simp [insert_deriv_end hx]
      · have ht : turn x = 0 := smoothTransition.zero_of_nonpos (by linarith)
        have hs : split l x = 0 := by simp [split,ramp,ht]
        simp [hs,ramp,ht,U_aa,act_one,smul_smul,he.ne']
  · rw [Matrix.smul_mul,smul_comm]

theorem lift_deriv (hc : Continuous F) (he : 0 < ε) (q l x : ℝ) :
    HasDerivAt (liftFlow F q l ε) (ε⁻¹ • (liftField F q l ε x * liftFlow F q l ε x)) x := by
  convert (((drift_deriv q x).div_const ε).exp.smul (gate_deriv hc he l x)) using 1
  · rfl
  rw [liftField,liftFlow,Matrix.mul_smul,add_mul,Matrix.smul_mul,one_mul,
    smul_add,smul_add,add_comm (_ • _ : Mat (r+1))]
  simp only [smul_smul,div_eq_mul_inv]
  ring_nf

theorem lift_initial (F : Path r) (q l ε : ℝ) : liftFlow F q l ε (-1) = 1 := by
  simp [liftFlow,drift,gate,split,ramp,insert_zero,turn_zero,U_aa]
  exact enlarge_one r


def kernel (r : ℕ) (p : (ℝ × ℝ × ℝ) × Mat r × ℝ) : Mat (r+1) :=
  speed p.1.1 p.2.2 • (1:Mat (r+1)) + lowerMap r
    (split' p.1.2.1 p.2.2,(p.1.2.2*deriv insert p.2.2) • coord r 0,deriv ramp p.2.2 • p.2.1)

theorem kernel_smooth (r k : ℕ) : ContDiff ℝ k (kernel r) := by
  have h1 : ContDiff ℝ k (deriv ramp) := (contDiff_infty_iff_deriv.mp ramp_smooth).2.of_le
    (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ k (deriv turn) := (contDiff_infty_iff_deriv.mp turn_smooth).2.of_le
    (by exact_mod_cast le_top)
  have h3 : ContDiff ℝ k (deriv insert) := (contDiff_infty_iff_deriv.mp insert_smooth).2.of_le
    (by exact_mod_cast le_top)
  unfold kernel speed split'
  fun_prop

theorem lift_smooth (k : ℕ) (hc : ContDiff ℝ k F) (q l ε : ℝ) :
    ContDiff ℝ k (liftField F q l ε) :=
  (kernel_smooth r k).comp (contDiff_const (c := (q,l,ε)) |>.prodMk
    ((hc.comp (ramp_smooth.of_le (by exact_mod_cast le_top))).prodMk contDiff_id))

theorem lift_formula (hc : Continuous F) (he : 0 < ε) (q l x : ℝ) :
    U (liftField F q l ε) ε x (-1) = liftFlow F q l ε x := by
  have h := U_classical (lift_smooth 0 (by simpa using hc) q l ε).continuous
    (lift_deriv hc he q l) x (-1)
  rwa [lift_initial,mul_one] at h

theorem lift_real (hr : ∀ t, realMat (F t)) (q l ε x : ℝ) : realMat (liftField F q l ε x) := by
  have hk : realVec ((ε*deriv insert x) • coord r 0) := by
    intro i
    simp [coord,Complex.real_smul]
    split <;> simp
  have ht : realMat (deriv ramp x • F (ramp x)) := by
    intro i j
    simp [Complex.real_smul,hr _ i j]
  intro i j
  rw [liftField,Matrix.add_apply,Complex.add_im,lower_real _ hk ht i j,add_zero]
  simp [Matrix.one_apply,Complex.real_smul]
  split <;> simp


theorem ramp_bounds (hx : x ∈ Icc (-1:ℝ) 1) : ramp x ∈ Icc (-1:ℝ) 1 := by
  have ht : 0 ≤ turn x := smoothTransition.nonneg _
  have ht' : turn x ≤ 1 := smoothTransition.le_one _
  unfold ramp
  exact ⟨by nlinarith [hx.1],by nlinarith [hx.2]⟩

theorem lift_contracts [NeZero r] (hc : Continuous F) (hF : ∀ t, ‖F t‖ ≤ 1)
    (he : 0 < ε) (hq : 0 < q) (hl : 0 < l) (hx : x ∈ Ioc (-1:ℝ) 0)
    (hs : ε * insert x < q * (x+1)) : ‖liftFlow F q l ε x‖ < 1 := by
  have ht : 0 ≤ turn x := smoothTransition.nonneg _
  have hi : 0 ≤ insert x := smoothTransition.nonneg _
  have hw : ramp x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.2 ht
  have hf := time_bound hc he hF hw
  have hz : ‖(exp (split l x/ε):ℂ)‖ ≤ exp (-ramp x/ε) := by
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    apply div_le_div_of_nonneg_right _ he.le
    unfold split
    nlinarith
  have hv := norm_act_le (U F ε (ramp x) 0) (coord r 0)
  rw [norm_coord (Nat.pos_of_ne_zero (NeZero.ne r)),mul_one] at hv
  rw [liftFlow,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp (drift q x/ε) * (exp (-ramp x/ε) + insert x * exp (-ramp x/ε)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine (lower_le hz hf _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_of_nonneg hi]
      exact mul_le_mul_of_nonneg_left (hv.trans hf) hi
    _ ≤ exp (drift q x/ε) * (exp (insert x) * exp (-ramp x/ε)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa [add_mul,add_comm] using
        mul_le_mul_of_nonneg_right (add_one_le_exp (insert x)) (exp_pos (-ramp x/ε)).le
    _ < 1 := by
      rw [← exp_add,← exp_add,exp_lt_one_iff]
      unfold drift
      field_simp
      nlinarith

theorem lift_entry [NeZero r] (hc : ∀ k : ℕ, ContDiff ℝ k F) (hr : ∀ t, realMat (F t))
    (hF : ∀ t, ‖F t‖ ≤ 1) (he : 0 < ε) (hq : 0 < q) (hl : 0 < l)
    (hs : ∀ x ∈ Ioc (-1:ℝ) 0, ε * insert x < q * (x+1)) : smoothEntry (liftField F q l ε) ε := by
  refine ⟨fun k => (lift_smooth k (hc k) q l ε).contDiffOn,
    fun x _ => lift_real hr q l ε x,fun v hv => ⟨by norm_num,zero_le_one,hv,?_⟩⟩
  intro x hx
  rw [radius,lift_formula (hc 0).continuous he]
  refine (norm_act_le _ _).trans_lt ?_
  rw [hv,mul_one]
  exact lift_contracts (hc 0).continuous hF he hq hl hx (hs x hx)

theorem lift_regular (r : ℕ) (M m : ℝ) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ F : Path r, cs 0 1 M (-1) 1 F → (∀ t, ‖F t‖ ≤ 1) →
      ∀ q ∈ Icc (0:ℝ) m, ∀ l ∈ Icc (0:ℝ) m, ∀ ε ∈ Icc (0:ℝ) 1,
      cs 0 1 C (-1) 1 (liftField F q l ε) := by
  let D := (Icc (0:ℝ) m ×ˢ Icc (0:ℝ) m ×ˢ Icc (0:ℝ) 1) ×ˢ
    Metric.closedBall (0:Mat r) 1 ×ˢ Icc (-1:ℝ) 1
  have hcompact : IsCompact D := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
    ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hconvex : Convex ℝ D :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      ((convex_closedBall _ _).prod (convex_Icc _ _))
  have hc : ContDiff ℝ 1 (kernel r) := kernel_smooth r 1
  have hr : ContDiff ℝ 1 ramp := ramp_smooth.of_le (by exact_mod_cast le_top)
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨R,hR⟩ := hr.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1:ℝ) 1) isCompact_Icc
  obtain ⟨B,hB⟩ := hcompact.exists_bound_of_continuousOn hc.continuous.continuousOn
  let L := max 1 (M*R)
  refine ⟨max 1 (max B (K*L)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro F hF hb q hq l hl ε he
  let v := fun x => ((q,l,ε), F (ramp x), x)
  have hv (x) (hx : x ∈ Icc (-1:ℝ) 1) : v x ∈ D :=
    ⟨⟨hq,hl,he⟩,by simpa using hb (ramp x),hx⟩
  change cs 0 1 _ _ _ (kernel r ∘ v)
  refine ⟨?_,?_,?_⟩
  · change ContDiffOn ℝ 0 _ _
    apply contDiffOn_zero.mpr
    apply hc.continuous.comp_continuousOn
    exact continuousOn_const.prodMk
      ((hF.1.continuousOn.comp hr.continuous.continuousOn fun _ h => ramp_bounds h).prodMk
        continuousOn_id)
  · intro k hk x hx
    rw [Nat.eq_zero_of_le_zero hk,iteratedDerivWithin_zero]
    exact (hB (v x) (hv x hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x hx y hy
    have h := hK.dist_le_mul (v x) (hv x hx) (v y) (hv y hy)
    rw [iteratedDerivWithin_zero,rpow_one,Function.comp_apply,Function.comp_apply,← dist_eq_norm]
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right B (K*L)).trans (le_max_right _ _)) (abs_nonneg _)))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold v
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Prod.dist_eq,Real.dist_eq]
    apply max_le
    · have hxy := hF.2.2 _ (ramp_bounds hx) _ (ramp_bounds hy)
      rw [iteratedDerivWithin_zero,rpow_one,← dist_eq_norm] at hxy
      have hh := hR.dist_le_mul x hx y hy
      rw [Real.dist_eq,Real.dist_eq] at hh
      refine hxy.trans ((mul_le_mul_of_nonneg_left hh hM.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    · exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)

end PulseReturn
end Crossing
