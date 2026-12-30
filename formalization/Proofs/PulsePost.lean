module

public import Proofs.PulsePath
public import Proofs.Twist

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

def weightAt (q ε x : ℝ) := exp ((3*x-q)/ε)
def headAt (q l ε x : ℝ) := exp ((4*x-q-l)/ε)

theorem weight_ratio (q l ε x : ℝ) : weightAt q ε x * ratio l ε x = headAt q l ε x := by
  rw [weightAt,ratio,headAt,← exp_add];congr 1;ring

def moved (F : Path r) (q l ε x : ℝ) (i : Bool) :=
  let W := U F ε x 0
  weightAt q ε x • lower (ratio l ε x) (if i then act W (coord r 0) else 0) W

def forward (F : Path r) (ε x : ℝ) :=
  exp (3*x/ε) • enlarge (exp (x/ε)) (U F ε x 0)

theorem matrix_eq [NeZero r] (u : ℝ → ℝ) (q l ε x : ℝ) (i : Bool) :
    pulseMatrix r u q l ε x i = moved (slowBlock r u ε) q l ε x i := by
  let W := U (slowBlock r u ε) ε x 0
  have hv (j : Fin r) : act W (coord r 0) j = W j 0 := by
    change ∑ k, W j k * coord r 0 k = _
    simp [coord,Fin.val_eq_zero_iff]
  unfold pulseMatrix moved
  dsimp only
  congr 1
  ext j k : 1
  cases j using Fin.cases <;> cases k using Fin.cases <;> cases i <;>
    simp [entryAt,ratio,Nat.pos_of_ne_zero (NeZero.ne r)]
  exact (hv _).symm

theorem generator (r : ℕ) (u : ℝ → ℝ) (ε x : ℝ) :
    pulseGenerator r u ε x = (3:ℝ) • (1 : Mat (r+1)) + enlarge 1 (slowBlock r u ε x) := by
  rw [pulseGenerator,← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  congr 1
  ext j k : 1
  cases j using Fin.cases <;> cases k using Fin.cases <;> simp [enlarge,entryAt]

theorem field_post' (r : ℕ) (u : ℝ → ℝ) (q l ε : ℝ) (hx : 0 ≤ x) :
    liftField (slowBlock r u ε) q l ε x = pulseGenerator r u ε x := by
  have ht : turn =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds (show -(1/4) < x by linarith)] with y hy
    exact turn_end (le_of_lt hy)
  have hr : ramp =ᶠ[𝓝 x] id := by
    filter_upwards [ht] with y hy
    simp [ramp,hy]
  rw [generator,liftField, speed,split',ht.deriv_eq,hr.deriv_eq,hr.eq_of_nhds,
    insert_deriv_end (by linarith)]
  simp [enlarge]

theorem flow_post (F : Path r) (q l ε : ℝ) (hx : 0 ≤ x) :
    liftFlow F q l ε x = moved F q l ε x true := by
  have hd : drift q x = 3*x-q := by rw [drift,ramp,turn_end (by linarith)];ring
  simp [liftFlow,gate,hd,split,ramp,turn_end (x := x) (by linarith),insert_end (x := x) (by linarith),
    moved,ratio,weightAt]

theorem forward_mul (F : Path r) (q l ε x : ℝ) (i : Bool) :
    forward F ε x * moved F q l ε 0 i = moved F q l ε x i := by
  rw [forward,moved,Matrix.smul_mul,Matrix.mul_smul,smul_smul,enlarge,lower_mul,
    moved,weightAt,← exp_add]
  have he : exp (3*x/ε + (3*0-q)/ε) = weightAt q ε x := by rw [weightAt];congr 1;ring
  rw [he]
  cases i <;> simp [U_aa,ratio,← Complex.exp_add] <;> ring_nf

theorem head_rows (r : ℕ) : (twoGroups (r+1)).headRows 0 = {0} := by
  ext k
  cases k using Fin.cases <;> simp [Groups.headRows,Groups.before,twoGroups]

theorem q_one (r : ℕ) : (twoGroups (r+1)).q 0 = 1 := by simp [Groups.q,head_rows]


theorem drift_radial {B : Mat (r+1)} (hb : ‖B‖ ≤ 1) :
    radial ((3:ℝ) • (1:Mat (r+1)) + B) 1 := by
  intro v
  rw [← real_inner_coord,act_add,smul_act,act_one,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h := (abs_real_inner_le_norm v (act B v)).trans
    (mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hb)) (norm_nonneg v))
  nlinarith [(abs_le.mp h).1]

theorem post_data [NeZero r] {B : Mat r} (hb : ‖B‖ ≤ 1) :
    let D := (3:ℝ) • (1:Mat (r+1)) + enlarge 1 B
    sigma 1 D = 4 ∧ alpha D 0 - alpha D 1 = 1 - sigma 1 B ∧ radial D 1 := by
  let E := (3:ℝ) • (1:Mat r) + B
  have he : ‖E‖ ≤ (4:ℂ).re := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_one]
    norm_num
    linarith
  have h : (3:ℝ) • (1:Mat (r+1)) + enlarge 1 B = enlarge 4 E := by
    rw [← enlarge_one r];unfold enlarge E
    rw [lower_smul,lower_add]
    norm_num [Complex.real_smul]
  have hi : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : sigma 1 (enlarge 4 E) = 4 := by
    rw [enlarge_high E (Nat.zero_le _) he]
    norm_num [sigma]
  have h2 := enlarge_high E hi he
  rw [sigma_sum (show 1+1 ≤ r+1 by omega),Fin.sum_univ_two,sigma_one E,alpha_translate] at h2
  rw [sigma_one] at h1
  simp only [Fin.val_zero,Fin.val_one] at h2
  dsimp only
  refine ⟨by rw [h,sigma_one,h1],?_,drift_radial (enlarge_le norm_one.le hb)⟩
  rw [h,sigma_one]
  norm_num at h2
  linarith

def pathData (A : Path (r+1)) (u : ℝ → ℝ) (q l ε : ℝ) : Prop :=
  smoothEntry A ε ∧ ∀ x ∈ Icc (0:ℝ) 1, A x = pulseGenerator r u ε x ∧
    (experiment A ε).Ux x = moved (slowBlock r u ε) q l ε x true

theorem pathData.invert (h : pathData A u q l ε) {t x : ℝ}
    (ht : t ∈ Icc (-1:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    (U A ε x t).det ≠ 0 := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable A volume (-1) 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.1.1 0).continuousOn.integrableOn_Icc
  rw [det_U hab hi (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])]
  exact Complex.exp_ne_zero _

theorem pathData.V (h : pathData A u q l ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).V x = forward (slowBlock r u ε) ε x := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable A volume (-1) 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.1.1 0).continuousOn.integrableOn_Icc
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hd := h.invert (left_mem_Icc.mpr hab) h0
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hc := U_compose hab hi left_mem_uIcc (z := 0) (x := x)
    (by rwa [uIcc_of_le hab]) (by rw [uIcc_of_le hab];exact ⟨h0.1.trans hx.1,hx.2⟩) ε
  apply hu.mul_left_inj.mp
  change U A ε x 0 * U A ε 0 (-1) = _
  have h00 : U A ε 0 (-1) = _ := (h.2 0 (left_mem_Icc.mpr zero_le_one)).2
  rw [hc,h00,forward_mul]
  exact (h.2 x hx).2

theorem pathData.R (h : pathData A u q l ε) :
    (experiment A ε).R = moved (slowBlock r u ε) q l ε 1 false := by
  have hd := h.invert (t := -1) (x := 1) (by norm_num) (by norm_num)
  change residualRows (twoGroups (r+1)) ((1:Mat (r+1))⁻¹ * U A ε 1 (-1)) = _
  have h1 : U A ε 1 (-1) = _ := (h.2 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [h1,moved,lower_smul] at hd
  rw [inv_one,one_mul,h1,moved,lower_smul,lower_residual hd,moved,lower_smul]
  simp [enlarge]

theorem pathData.Y (h : pathData A u q l ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).Y x = moved (slowBlock r u ε) q l ε x false := by
  let T := experiment A ε
  have hv : (T.V 1).det ≠ 0 := h.invert (t := 0) (x := 1) (by norm_num) (by norm_num)
  change (1 : Mat (r+1)) * (T.V x * (T.V 1)⁻¹) * T.R = _
  rw [one_mul,mul_assoc,h.R,← forward_mul,← h.V (right_mem_Icc.mpr zero_le_one),
    ← mul_assoc (T.V 1)⁻¹,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv),
    one_mul,h.V hx,forward_mul]


theorem pathData.spectrum [NeZero r] (h : pathData A u q l ε)
    (hb : ∀ t, ‖slowBlock r u ε t‖ ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    sigma 1 (A x) = 4 ∧ gap (twoGroups (r+1)) A 0 x = 1 - sigma 1 (slowBlock r u ε x) ∧
      radial (A x) 1 := by
  unfold gap
  rw [q_one,(h.2 x hx).1,generator]
  exact post_data (hb x)

theorem pathData.S_one [NeZero r] (h : pathData A u q l ε)
    (hb : ∀ t, ‖slowBlock r u ε t‖ ≤ 1) : S A 1 1 0 = 4 := by
  rw [S,intervalIntegral.integral_congr (g := fun _ => 4)]
  · norm_num
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact (h.spectrum hb hx).1

theorem pathData.gaps [NeZero r] (h : pathData A u q l ε)
    (hu : pulse r u) (hb : ∀ t, ‖slowBlock r u ε t‖ ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).gaps 0 x = x - S (slowBlock r u ε) 1 x 0 := by
  change (∫ t in (0:ℝ)..x, gap (twoGroups (r+1)) A 0 t) = _
  rw [intervalIntegral.integral_congr (g := fun t => 1 - sigma 1 (slowBlock r u ε t))]
  · have hI : IntervalIntegrable (fun t => sigma 1 (slowBlock r u ε t)) volume 0 x :=
      ((continuous_sigma r 1).comp
      (slow_smooth r hu ε 0).continuous).intervalIntegrable 0 x (μ := volume)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hI]
    simp [S]
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  exact (h.spectrum hb (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans hx.2⟩)).2.1

theorem path_exists (hr : 2 ≤ r) (hu : pulse r u) (ha : 0 < a) (b : ℝ) :
    ∃ C > (0:ℝ), nearZero fun ε => ∀ q ∈ Icc a b, ∀ l ∈ Ioc (0:ℝ) b,
      ∃ A : Path (r+1), pathData A u q l ε ∧ cs 0 1 C (-1) 1 A := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨M,hM,hm⟩ := slow_regular hr hu
  obtain ⟨C,hC,hc⟩ := lift_regular r M b hM
  obtain ⟨k,hk,hki⟩ := insert_bound
  refine ⟨C,hC,?_⟩
  unfold nearZero at *
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    eps_tends.eventually_lt_const (div_pos ha hk),hm,slow_small hr hu] with ε he he' hε hm hs
  intro q hq l hl
  have hb := fun t => (hs t).1
  refine ⟨liftField (slowBlock r u ε) q l ε,⟨?_,?_⟩,
    hc _ (hm _ _ (by norm_num)) hb q ⟨ha.le.trans hq.1,hq.2⟩ l ⟨hl.1.le,hl.2⟩ ε ⟨he.le,he'.le⟩⟩
  · refine lift_entry (slow_smooth _ hu ε) (fun t => loop_real _ _) hb he (ha.trans_le hq.1) hl.1 ?_
    intro x hx
    refine (mul_le_mul_of_nonneg_left (hki x ⟨hx.1.le,hx.2⟩) he.le).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (((lt_div_iff₀ hk).mp hε).trans_le hq.1) (by linarith [hx.1])
  · intro x hx
    exact ⟨field_post' _ _ _ _ _ hx.1,(lift_formula (slow_smooth _ hu ε 0).continuous he q l x).trans
      (flow_post _ _ _ _ hx.1)⟩

end PulseReturn
end Crossing
