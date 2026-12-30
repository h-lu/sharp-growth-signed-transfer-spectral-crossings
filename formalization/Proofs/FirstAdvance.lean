module

public import Proofs.Concave
public import Proofs.Hit
public import Proofs.Slopes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem first_after {a b c : ℝ} {f : ℝ → ℝ} (hac : a < c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc c b)) (hin : ∀ y ∈ Ioc a c, f y < 0) (he : 0 ≤ f b) :
    ∃ x ∈ Ioc c b, firstZero a b f x := by
  let t := hitLevel c b f 0
  have ht : t ≤ (b:EReal) := hitLevel_le (right_mem_Icc.mpr hcb) he
  have hl : (c:EReal) ≤ t := le_hitLevel fun x hx _ => EReal.coe_le_coe_iff.mpr hx.1
  have heq := EReal.coe_toReal (ht.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hl).ne'
  have h := firstZero_of_hit hac hf hin heq.symm
  exact ⟨_,⟨lt_of_not_ge fun hx => (hin _ ⟨h.1.1,hx⟩).ne h.2.1,h.1.2⟩,h⟩

namespace Sharp
open Examples Perron Real
variable {m j : ℕ} {s K γ α ε a b x y C M d : ℝ} {u : ℝ → ℝ} {F : Path m}

theorem crossing {f : ℝ → ℝ} (hK : 0 < K) (hM : 2*M < K) (hγ : 0 ≤ γ)
    (he : 0 < ε) (hd : 0 < d) (hε : C*ε ≤ K/2)
    (hc : ContinuousOn f (Icc 0 (3/2)))
    (hl : ∀ x ∈ Ioc (-1:ℝ) 0, f x ≤ K*(x^2-1)/2+M*(x+1))
    (ha : ∀ x ∈ Icc (-1:ℝ) (3/2), |f x - (K*(x^2-1)/2+γ*d*(x+1))| ≤ C*ε) :
    ∃ x, firstZero (-1) (3/2) f x ∧ |x-(1-2*γ*d/K)| ≤ 2*C/K*ε := by
  have hin (x) (hx : x ∈ Ioc (-1:ℝ) 0) : f x < 0 := by
    have hn : K*(x-1)/2+M < 0 := by nlinarith [hx.2]
    linarith [mul_neg_of_neg_of_pos hn (show 0 < x+1 by linarith [hx.1]),hl x hx]
  have hb : 0 ≤ f (3/2) := by
    linarith [(abs_le.mp (ha (3/2) (by norm_num))).1,show 0 ≤ γ*d by positivity]
  obtain ⟨x,hx,hz⟩ := first_after (by norm_num) (by norm_num) hc hin hb
  refine ⟨x,hz,?_⟩
  have hh := ha x (Ioc_subset_Icc_self hz.1)
  rw [hz.2.1,zero_sub,abs_neg] at hh
  have heq : K*(x^2-1)/2+γ*d*(x+1) = (x+1)*(K/2)*(x-(1-2*γ*d/K)) := by
    field_simp
    ring
  have hxp : 1 ≤ x+1 := by linarith [hx.1]
  rw [heq,abs_mul,abs_of_pos (mul_pos (by linarith) (by positivity))] at hh
  apply le_of_mul_le_mul_left _ (show 0 < K/2 by positivity)
  calc
    _ ≤ (x+1)*(K/2)*|x-(1-2*γ*d/K)| :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hxp) (abs_nonneg _)
    _ ≤ C*ε := hh
    _ = _ := by field_simp


theorem level_early (hm : 2 ≤ m) (hc : Continuous F) (hF : regular s M (-1) (3/2) F)
    (he : 0 < ε) (K : ℝ) (hx : x ∈ Ioc (-1:ℝ) 0) :
    level (drift F K) ε (-1) (coord m 0) x ≤ K*(x^2-1)/2 + M*(x+1) := by
  have hab : (-1:ℝ) ≤ 3/2 := by norm_num
  have hn := norm_coord (show 0 < m by omega)
  have hv := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hl := level_bound hab hc.integrableOn_Icc (left_mem_Icc.mpr hab) hv he hF.bound
    (left_mem_Icc.mpr hab) (show x ∈ Icc (-1:ℝ) (3/2) from ⟨hx.1.le,hx.2.trans (by norm_num)⟩)
  have hz : level F ε (-1) (coord m 0) (-1) = 0 := by simp [level,radius,U_aa,hn]
  rw [hz,sub_zero,abs_of_nonneg (sub_nonneg.mpr hx.1.le),sub_neg_eq_add] at hl
  rw [drift_level hc _ _ _ _ he hv hx.1.le,neg_sq,one_pow]
  exact add_le_add_right ((le_abs_self _).trans hl) _

theorem frozen_early (hm : 2 ≤ m) (hc : Continuous F) (hF : regular s M (-1) (3/2) F)
    (K : ℝ) (hx : x ∈ Ioc (-1:ℝ) 0) :
    S (drift F K) 1 x (-1) ≤ K*(x^2-1)/2 + M*(x+1) := by
  let _ : NeZero m := ⟨by omega⟩
  rw [drift_S hc,neg_sq,one_pow]
  apply add_le_add_right
  have hu : ∀ t ∈ uIoc (-1:ℝ) x, ‖sigma 1 (F t)‖ ≤ M := by
    intro t ht
    rw [uIoc_of_le hx.1.le] at ht
    rw [Real.norm_eq_abs,sigma_one]
    exact (alpha_abs (F t) 0).trans (hF.bound _ ⟨ht.1.le,ht.2.trans (hx.2.trans (by norm_num))⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1.le),sub_neg_eq_add] at h
  exact (le_abs_self _).trans h

theorem gap_pos (hm : 2 ≤ m) (hα : 0 ≤ α) (hg : 0 < margin m γ α) : α < γ := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 ≤ (m-1:ℝ)^2 := by nlinarith
  unfold margin at hg
  linarith [le_mul_of_one_le_left hα h1]

def errorCost (K C : ℝ) := C + 4*C/K

theorem advance_pair (hm : 2 ≤ m) (hc : Continuous F) (hF : regular s M (-1) (3/2) F)
    (hK : 0 < K) (hM : 2*M < K) (hα : 0 ≤ α) (hg : α < γ)
    (he : 0 < ε) (hd : 0 < d) (hC : 0 < C) (hε : C*ε ≤ K/2) (hsmall : 2*C*ε < (γ-α)*d)
    (ha : ∀ t ∈ Icc (-1:ℝ) (3/2),
      |level (drift F K) ε (-1) (coord m 0) t - (K*(t^2-1)/2 + γ*d*(t+1))| ≤ C*ε ∧
      |S (drift F K) 1 t (-1) - (K*(t^2-1)/2 + α*d*(t+1))| ≤ C*ε) :
    advance (drift F K) ε K γ α (errorCost K C) d := by
  have hA := drift_cont hc K
  have hab : (-1:ℝ) ≤ 3/2 := by norm_num
  have hv := norm_ne_zero_iff.mp ((norm_coord (show 0 < m by omega)).trans_ne one_ne_zero)
  have hf := (level_cont hab hA.integrableOn_Icc (left_mem_Icc.mpr hab) hv ε).mono
    (Icc_subset_Icc (show (-1:ℝ) ≤ 0 by norm_num) le_rfl)
  have hs : Continuous (fun x => S (drift F K) 1 x (-1)) :=
    intervalIntegral.continuous_primitive (((continuous_sigma _ _).comp hA).intervalIntegrable) _
  obtain ⟨xe,hxe,he'⟩ := crossing hK hM (hα.trans hg.le) he hd hε hf
    (fun _ => level_early hm hc hF he K) (fun x hx => (ha x hx).1)
  obtain ⟨xa,hxa,ha'⟩ := crossing hK hM hα he hd hε hs.continuousOn
    (fun _ => frozen_early hm hc hF K) (fun x hx => (ha x hx).2)
  have herr : C*ε ≤ errorCost K C * ε :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le
  have hc' : 2*C/K*ε ≤ errorCost K C * ε := by
    unfold errorCost
    apply mul_le_mul_of_nonneg_right _ he.le
    field_simp
    nlinarith
  have hh : 2*C/K*ε + 2*C/K*ε < 2*(γ-α)*d/K := by
    field_simp
    linarith
  have hsplit : 2*(γ-α)*d/K = 2*γ*d/K-2*α*d/K := by ring
  rw [hsplit] at hh
  refine ⟨fun x hx => ⟨(ha x hx).1.trans herr,(ha x hx).2.trans herr⟩,
    xe,xa,(firstReturn_iff hab he hA.integrableOn_Icc hv).mpr hxe,hxe,hxa,?_,he'.trans hc',?_⟩
  · linarith [(abs_le.mp ha').1,(abs_le.mp he').2]
  · have hcost : 2*C/K*ε + 2*C/K*ε ≤ errorCost K C * ε := by
      unfold errorCost
      field_simp
      nlinarith [show 0 < C*K*ε by positivity]
    rw [hsplit]
    rw [abs_le] at *
    constructor <;> linarith

end Sharp
end Crossing
