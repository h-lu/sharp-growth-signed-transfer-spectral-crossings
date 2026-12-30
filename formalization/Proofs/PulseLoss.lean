module

public import Proofs.PulsePost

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

theorem log_tight (he : 0 < ε) {y : ℝ} (h1 : exp (a/ε) ≤ y) (h2 : y ≤ 2*exp (a/ε)) :
    a ≤ ε*log y ∧ ε*log y ≤ a+ε := by
  have hy := (exp_pos _).trans_le h1
  have hh := log_le_log (exp_pos _) h1
  have hl := log_le_log hy h2
  rw [log_exp] at hh
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
  rw [mul_comm]
  exact ⟨(div_le_iff₀ he).mp hh, (le_div_iff₀ he).mp (by
    rw [add_div,div_self he.ne'];linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])⟩

theorem moved_start [NeZero r] (F : Path r) (q : ℝ) (he : 0 < ε) (hl : 0 ≤ l) :
    -q ≤ ε*log ‖moved F q l ε 0 true‖ ∧ ε*log ‖moved F q l ε 0 true‖ ≤ -q+ε := by
  have hv := norm_coord (Nat.pos_of_ne_zero (NeZero.ne r))
  have hz : ‖(ratio l ε 0:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg ratio_pos.le,ratio,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  have hd := (lower_ge (ratio l ε 0) (coord r 0) (1:Mat r)).2
  have hu := lower_le hz (norm_one (α := Mat r)).le (coord r 0)
  rw [hv] at hd hu
  simp only [moved,U_aa,act_one,ite_true,norm_smul,weightAt,mul_zero,zero_sub,
    Real.norm_of_nonneg (exp_pos _).le]
  apply log_tight he
  · exact le_mul_of_one_le_right (exp_pos _).le hd
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

theorem moved_end [NeZero r] {K : ℝ} (q : ℝ) (he : 0 < ε)
    (hf : ‖U F ε 1 0‖ ≤ exp (K/ε)) (hl : K ≤ 1-l) :
    4-q-l ≤ ε*log ‖moved F q l ε 1 true‖ ∧ ε*log ‖moved F q l ε 1 true‖ ≤ 4-q-l+ε := by
  have hf' : ‖U F ε 1 0‖ ≤ ratio l ε 1 :=
    hf.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right hl he.le))
  have hz : ‖(ratio l ε 1:ℂ)‖ = ratio l ε 1 := Complex.norm_of_nonneg ratio_pos.le
  have hv := norm_act_le (U F ε 1 0) (coord r 0)
  rw [norm_coord (Nat.pos_of_ne_zero (NeZero.ne r)),mul_one] at hv
  have hd := (lower_ge (ratio l ε 1) (act (U F ε 1 0) (coord r 0)) (U F ε 1 0)).1
  have hu := lower_le hz.le hf' (act (U F ε 1 0) (coord r 0))
  rw [hz] at hd
  have hw : 0 < weightAt q ε 1 := exp_pos _
  simp only [moved,ite_true,norm_smul,Real.norm_of_nonneg hw.le]
  have hs : exp ((4-q-l)/ε) = weightAt q ε 1 * ratio l ε 1 := by
    rw [weight_ratio,headAt,mul_one]
  apply log_tight he
  · rw [hs]
    exact mul_le_mul_of_nonneg_left hd hw.le
  rw [hs,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hw.le

theorem pathData.loss [NeZero r] (h : pathData A u q l ε) (he : 0 < ε) (hl : 0 ≤ l)
    (hb : ∀ t, ‖slowBlock r u ε t‖ ≤ 1) {K : ℝ}
    (hf : ‖U (slowBlock r u ε) ε 1 0‖ ≤ exp (K/ε)) (hk : K ≤ 1-l) :
    let T := experiment A ε
    |T.loss .largest (actualCap T) 0 - l| ≤ ε := by
  change |S A ((twoGroups (r+1)).q 0) 1 0 + ε *
    log (vol ((twoGroups (r+1)).q 0) ((experiment A ε).Ux 0) /
      vol ((twoGroups (r+1)).q 0) ((experiment A ε).Ux 1)) - l| ≤ ε
  have h0 : (experiment A ε).Ux 0 = _ := (h.2 0 (left_mem_Icc.mpr zero_le_one)).2
  have h1 : (experiment A ε).Ux 1 = _ := (h.2 1 (right_mem_Icc.mpr zero_le_one)).2
  have hu (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : ‖(experiment A ε).Ux x‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro hz
    have hd := h.invert (t := -1) (by norm_num) hx
    change U A ε x (-1) = 0 at hz
    rw [hz,Matrix.det_zero] at hd
    contradiction
  rw [q_one,h.S_one hb,vol_first,vol_first,log_div (hu _ (by norm_num)) (hu _ (by norm_num)),
    h0,h1,mul_sub]
  have ha := moved_start (slowBlock r u ε) q he hl
  have hb' := moved_end q he hf hk
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem tail_bound [NeZero r] (F : Path r) (ε x : ℝ) :
    let J := (twoGroups (r+1)).tailRows 0
    ‖rect (forward F ε x) J J‖ ≤ exp (3*x/ε) * ‖U F ε x 0‖ := by
  let J := (twoGroups (r+1)).tailRows 0
  have hn (i : J) : i.val ≠ 0 := by
    have h := i.property
    simp [J,Groups.tailRows,twoGroups] at h
    intro he;rw [ite_eq_left he] at h;omega
  let f : J → Fin r := fun i => i.val.pred (hn i)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Fin.pred_inj.mp h)
  let _ : Nonempty J := ⟨⟨(0:Fin r).succ,by simp [J,Groups.tailRows,twoGroups]⟩⟩
  have hr : rect (forward F ε x) J J = exp (3*x/ε) • (U F ε x 0).submatrix f f := by
    ext i j : 1
    change forward F ε x i.val j.val = exp (3*x/ε) • U F ε x 0 (f i) (f j)
    conv_lhs =>
      rw [← i.val.succ_pred (hn i),← j.val.succ_pred (hn j)]
    simp only [forward,Matrix.smul_apply,enlarge,lowerss,f]
  dsimp only
  rw [hr,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_minor _ hi hi) (exp_pos _).le

theorem pathData.chi [NeZero r] (h : pathData A u q l ε) {K : ℝ}
    (hf : ‖U (slowBlock r u ε) ε 1 0‖ ≤ exp (K/ε)) :
    (experiment A ε).χ 0 1 ≤ exp ((K-1)/ε) := by
  let V := forward (slowBlock r u ε) ε 1
  have hv : V 0 0 = (exp (4/ε) : ℂ) := by
    simp only [V,forward,Matrix.smul_apply,enlarge,lower00,Complex.real_smul,
      ← Complex.ofReal_mul,← exp_add]
    ring_nf
  change ‖rect ((experiment A ε).V 1) ((twoGroups (r+1)).tailRows 0)
    ((twoGroups (r+1)).tailRows 0)‖ * ‖(rect ((experiment A ε).V 1)
      ((twoGroups (r+1)).headRows 0) ((twoGroups (r+1)).headRows 0))⁻¹‖ ≤ _
  rw [h.V (right_mem_Icc.mpr zero_le_one),head_rows,
    single_rect_inv_norm V 0 (by rw [hv];simp),hv,Complex.norm_of_nonneg (exp_pos _).le,
    ← exp_neg]
  refine (mul_le_mul_of_nonneg_right ((tail_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left hf (exp_pos _).le)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add];congr 1;ring

theorem pathData.Q [NeZero r] (h : pathData A u q l ε) (he : 0 < ε) (hl : 0 ≤ l)
    (hb : ∀ t, ‖slowBlock r u ε t‖ ≤ 1) {K : ℝ}
    (hf : ‖U (slowBlock r u ε) ε 1 0‖ ≤ exp (K/ε)) (hc : 0 < c)
    (hk : l+ε+K+c ≤ 1) :
    let T := experiment A ε
    T.Q .largest (actualCap T) 1 ≤ exp (-c/ε) := by
  let T := experiment A ε
  let f := fun i => exp (max (T.loss .largest (actualCap T) i) 0 / ε) * T.χ i 1
  change sSup {z : ℝ | ∃ i < 1, z = f i} ≤ _
  have heq : {z : ℝ | ∃ i < 1, z = f i} = {f 0} := by ext;simp
  rw [heq,csSup_singleton]
  have hloss := (abs_le.mp (h.loss he hl hb hf (by linarith))).2
  refine (mul_le_mul_of_nonneg_left (h.chi hf) (exp_pos _).le (a := _)).trans ?_
  rw [← exp_add,exp_le_exp,← add_div]
  apply div_le_div_of_nonneg_right _ he.le
  dsimp only [T]
  cases max_choice ((experiment A ε).loss .largest (actualCap (experiment A ε)) 0) 0 with
  | inl h' => rw [h'];linarith
  | inr h' => rw [h'];linarith

end PulseReturn
end Crossing
