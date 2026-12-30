module

public import Proofs.ShearLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Shear
open Examples Real
variable {u r ε x a b c : ℝ} {A : Path 2}

theorem shear_act_sq (u r ε x : ℝ) (v : Vec 2) :
    ‖act (shear u r ε x true) v‖^2 =
      fast u r ε x ^ 2 * ‖v 0‖^2 + slow u ε x ^ 2 * ‖v 0 + v 1‖^2 := by
  rw [true_eq,act_sq,← mul_add,norm_mul,norm_mul,Complex.norm_of_nonneg fast_pos.le,
    Complex.norm_of_nonneg slow_pos.le,mul_pow,mul_pow]

theorem shear_strict (u r : ℝ) (he : 0 < ε) {v : Vec 2} (hv : v 0 ≠ 0) :
    StrictMono fun y => ‖act (shear u r ε y true) v‖ := by
  intro y z hyz
  have hf : fast u r ε y < fast u r ε z :=
    exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right he).mpr (by linarith))
  have hs : slow u ε y < slow u ε z :=
    exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right he).mpr (by linarith))
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shear_act_sq,shear_act_sq]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right ((sq_lt_sq₀ fast_pos.le fast_pos.le).mpr hf)
      (pow_pos (norm_pos_iff.mpr hv) _))
    (mul_le_mul_of_nonneg_right ((sq_le_sq₀ slow_pos.le slow_pos.le).mpr hs.le) (sq_nonneg _))

theorem first_of_shear (h : shearPath A u r ε) (he : 0 < ε) {v : Vec 2}
    (hv : ‖v‖ = 1) (h0 : v 0 ≠ 0) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : ‖act (shear u r ε x true) v‖ = 1) : firstReturn A ε (-1) 1 v x := by
  refine ⟨⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩,?_,?_⟩
  · rw [radius,(h.2 x hx).2,hy]
  intro y hh
  rcases le_total y 0 with hle|hle
  · exact (h.1.2.2 v hv).2.2.2 _ ⟨hh.1,hle⟩
  · rw [radius,(h.2 y ⟨hle,hh.2.le.trans hx.2⟩).2,← hy]
    exact shear_strict u r he h0 hh.2

theorem predicted_norm (u r ε x : ℝ) :
    ‖act (shear u r ε x false) (coord 2 0)‖ = fast u r ε x := by
  rw [false_eq]
  apply (sq_eq_sq₀ (norm_nonneg _) fast_pos.le).mp
  rw [act_coord_sq]
  simp

theorem true_first_sq (u r ε x : ℝ) : ‖act (shear u r ε x true) (coord 2 0)‖^2 =
    fast u r ε x ^ 2 + slow u ε x ^ 2 := by rw [true_eq,act_coord_sq]

theorem early_hit (h : shearPath A u r ε) (he : 0 < ε) (hu : u ∈ Icc (0:ℝ) 1)
    (hr : u ≤ r) : ∃ xe, firstReturn A ε (-1) 1 (coord 2 0) xe ∧ |xe-u| ≤ ε := by
  let f := fun y => fast u r ε y ^ 2 + slow u ε y ^ 2
  have hinit := (h.1.2.2 _ norm_first).2.2.2 0 (by constructor <;> norm_num)
  rw [radius,(h.2 0 (left_mem_Icc.mpr zero_le_one)).2] at hinit
  have hlo : f 0 ≤ 1 := by
    unfold f
    rw [← true_first_sq]
    nlinarith [norm_nonneg (act (shear u r ε 0 true) (coord 2 0))]
  have hhi : 1 ≤ f u := by
    simp only [f,slow,sub_self,zero_div,exp_zero,one_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hc : Continuous f := by unfold f fast slow; fun_prop
  obtain ⟨xe,hxe,hf⟩ := intermediate_value_Icc hu.1 hc.continuousOn (show 1 ∈ Icc (f 0) (f u)
    from ⟨hlo,hhi⟩)
  have hx : ‖act (shear u r ε xe true) (coord 2 0)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [true_first_sq,one_pow]
    exact hf
  refine ⟨xe,first_of_shear h he norm_first (by simp [coord]) ⟨hxe.1,hxe.2.trans hu.2⟩ hx,?_⟩
  have hb : fast u r ε xe ≤ slow u ε xe := exp_le_exp.mpr
    ((div_le_div_iff_of_pos_right he).mpr (by linarith [hxe.2]))
  have hp : 0 < fast u r ε xe := fast_pos
  have hs : (1:ℝ) ≤ 2 * slow u ε xe := by
    unfold f at hf
    nlinarith
  have hc' : 0 < slow u ε xe := slow_pos
  have hi := (div_le_iff₀ hc').mpr (show 1 ≤ 2 * slow u ε xe from hs)
  rw [one_div,slow, ← exp_neg, ← neg_div,neg_sub] at hi
  have hm : (u-xe)/ε ≤ 1 := by linarith [add_one_le_exp ((u-xe)/ε)]
  rw [abs_of_nonpos (sub_nonpos.mpr hxe.2),neg_sub]
  exact (div_le_one he).mp hm


theorem symmetric_case (h : shearPath A u u ε) (hu : u ∈ Icc (0:ℝ) 1) :
    let T := experiment A ε
    let v := coord 2 0
    ‖act (T.Ux u) v - act (T.Y u) v‖ / ‖act (T.Ux u) v‖ = 1 / √2 := by
  dsimp only
  rw [experiment_U h hu,experiment_Y h hu]
  have h1 : fast u u ε u = 1 := by simp [fast,show 2*u-u-u = 0 by ring]
  have h2 : slow u ε u = 1 := by simp [slow]
  have hd : ‖act (shear u u ε u true) (coord 2 0)‖ = √2 := by
    symm
    rw [sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _),true_first_sq,h1,h2]
    norm_num
  rw [hd,true_eq,false_eq,h1,h2]
  have diff : act (tri 1 1 1) (coord 2 0) - act (tri 1 1 0) (coord 2 0) =
      act (tri 0 0 1) (coord 2 0) := by
    have hh : tri 1 1 1 - tri 1 1 0 = tri 0 0 1 := by rw [tri_sub]; norm_num
    rw [← hh]
    simp only [act,map_sub,LinearMap.sub_apply]
  rw [diff]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [act_coord_sq]
  norm_num

end Shear
open Examples Shear

theorem shearEarly (p u r : ℝ) (hp : 0 < p) (hu : p < u) (hr : u < r) (h : r < 1) :
    ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), nearZero fun ε =>
      (∀ A, shearPath A u r ε →
        let T := experiment A ε
        let v := coord 2 0
        |T.loss .largest (actualCap T) 0 - r| ≤ C*ε ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ‖act (T.Y x) v‖ = 1 ↔ x = (u+r)/2) ∧
        ∃ xe, firstReturn A ε (-1) 1 v xe ∧ |xe-u| ≤ η) ∧
      ∀ A, shearPath A p p ε →
        let T := experiment A ε
        let v := coord 2 0
        ‖act (T.Ux p) v - act (T.Y p) v‖ / ‖act (T.Ux p) v‖ = 1 / Real.sqrt 2 := by
  refine ⟨1,zero_lt_one,?_⟩
  intro η hη
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually (gt_mem_nhds hη)] with ε he hs
  have hu' := hp.trans hu
  refine ⟨?_,fun A hA => symmetric_case hA ⟨hp.le,(hu.trans (hr.trans h)).le⟩⟩
  intro A hA
  refine ⟨?_,?_,?_⟩
  · rw [one_mul]
    exact largest_error hA he ⟨(hu'.trans hr).le,h.le⟩
  · intro x hx
    rw [experiment_Y hA hx,predicted_norm,fast,Real.exp_eq_one_iff,div_eq_zero_iff]
    constructor
    · rintro (h'|h') <;> linarith
    · exact fun eq => Or.inl (by linarith)
  · obtain ⟨xe,hxe,hh⟩ := early_hit hA he ⟨hu'.le,(hr.trans h).le⟩ hr.le
    exact ⟨xe,hxe,hh.trans (le_of_lt hs)⟩

end Crossing
