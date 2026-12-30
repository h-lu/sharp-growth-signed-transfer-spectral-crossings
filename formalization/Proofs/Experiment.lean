module

public import Proofs.Triangle
public import Proofs.Spectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Shear
open Examples Real
variable {u r ε x a b c : ℝ} {A : Path 2}

def fast (u r ε x : ℝ) := exp ((2*x-u-r)/ε)
def slow (u ε x : ℝ) := exp ((x-u)/ε)
def ratio (r ε x : ℝ) := exp ((x-r)/ε)
def post (ε x : ℝ) := tri (exp (2*x/ε)) (exp (x/ε)) 0

theorem fast_pos : 0 < fast u r ε x := exp_pos _
theorem slow_pos : 0 < slow u ε x := exp_pos _
theorem ratio_pos : 0 < ratio r ε x := exp_pos _

theorem slow_ratio (u r ε x : ℝ) : slow u ε x * ratio r ε x = fast u r ε x := by
  rw [slow,ratio,fast, ← exp_add]
  congr 1
  ring

theorem true_eq (u r ε x : ℝ) :
    shear u r ε x true = tri (fast u r ε x) (slow u ε x) (slow u ε x) := by
  have h : shear u r ε x true = slow u ε x • tri (ratio r ε x) 1 1 := by
    simp [shear,tri,slow,ratio]
  rw [h,tri_smul,slow_ratio,mul_one]

theorem false_eq (u r ε x : ℝ) :
    shear u r ε x false = tri (fast u r ε x) (slow u ε x) 0 := by
  have h : shear u r ε x false = slow u ε x • tri (ratio r ε x) 1 0 := by
    simp [shear,tri,slow,ratio]
  rw [h,tri_smul,slow_ratio,mul_one,mul_zero]

theorem post_true (u r ε x : ℝ) : post ε x * shear u r ε 0 true = shear u r ε x true := by
  rw [post, true_eq, true_eq, tri_mul, zero_mul, zero_add]
  simp only [fast,slow,← exp_add]
  ring_nf

theorem post_false (u r ε x : ℝ) : post ε x * shear u r ε 0 false = shear u r ε x false := by
  rw [post, false_eq, false_eq, tri_mul, zero_mul, zero_add, mul_zero]
  simp only [fast,slow,← exp_add]
  ring_nf

theorem experiment_U (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).Ux x = shear u r ε x true := (h.2 x hx).2

theorem experiment_V (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).V x = post ε x := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hint : IntervalIntegrable A volume (-1) 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.1.1 0).continuousOn.integrableOn_Icc
  have h0 := (h.2 0 (left_mem_Icc.mpr zero_le_one)).2
  have hd : (U A ε 0 (-1)).det ≠ 0 := by
    rw [h0,true_eq]
    exact tri_det fast_pos slow_pos _
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hc := U_compose hab hint (left_mem_uIcc) (z := 0) (x := x)
    (by rw [uIcc_of_le hab]; constructor <;> norm_num)
    (by rw [uIcc_of_le hab]; exact ⟨neg_nonpos.mpr zero_le_one |>.trans hx.1,hx.2⟩) ε
  apply hu.mul_left_inj.mp
  change U A ε x 0 * U A ε 0 (-1) = _
  rw [hc,h0,post_true]
  exact (h.2 x hx).2


theorem experiment_R (h : shearPath A u r ε) :
    (experiment A ε).R = shear u r ε 1 false := by
  change residualRows (twoGroups 2) ((1 : Mat 2)⁻¹ * (experiment A ε).Ux 1) = _
  rw [inv_one, one_mul, experiment_U h (right_mem_Icc.mpr zero_le_one),
    true_eq, false_eq, tri_residual fast_pos slow_pos]

theorem experiment_Y (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).Y x = shear u r ε x false := by
  let T := experiment A ε
  have hv : (T.V 1).det ≠ 0 := by
    rw [show T.V 1 = post ε 1 from experiment_V h (right_mem_Icc.mpr zero_le_one)]
    exact tri_det (exp_pos _) (exp_pos _) _
  change (1 : Mat 2) * (T.V x * (T.V 1)⁻¹) * T.R = _
  rw [one_mul, mul_assoc, experiment_R h, ← post_false, ← experiment_V h
    (right_mem_Icc.mpr zero_le_one), ← mul_assoc (T.V 1)⁻¹,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv), one_mul,experiment_V h hx,post_false]

theorem head_eq : (twoGroups 2).headRows 0 = {0} := by
  ext k
  fin_cases k <;> simp [Groups.headRows,Groups.before,twoGroups]

theorem tail_eq : (twoGroups 2).tailRows 0 = {1} := by
  ext k
  fin_cases k <;> simp [Groups.tailRows,twoGroups]

theorem q_eq : (twoGroups 2).q 0 = 1 := by simp [Groups.q,head_eq]

theorem diag_parts : parts !![(2:ℂ),0;0,1] = [2,1] := by
  have hed : (!![(2:ℂ),0;0,1] : Mat 2) = Matrix.diagonal ![(2:ℂ),1] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hl : labels (!![(2:ℂ),0;0,1] : Mat 2) ![(2:ℂ),1] := by
    rw [labels, roots, hed, roots_diagonal]
  rw [hl.parts_eq]
  · norm_num [List.ofFn_succ]
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at *

theorem experiment_gap (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).gaps 0 x = x := by
  have hg : ∀ t ∈ uIcc 0 x, gap (twoGroups 2) A 0 t = 1 := by
    rw [uIcc_of_le hx.1]
    intro t ht
    rw [gap,q_eq,(h.2 t ⟨ht.1,ht.2.trans hx.2⟩).1,alpha,alpha,diag_parts]
    norm_num
  change (∫ t in (0:ℝ)..x, gap (twoGroups 2) A 0 t) = x
  rw [intervalIntegral.integral_congr (g := fun _ => 1) (fun t ht => hg t ht)]
  simp

theorem experiment_S (h : shearPath A u r ε) : S A 1 1 0 = 2 := by
  have hs : ∀ t ∈ uIcc (0:ℝ) 1, sigma 1 (A t) = 2 := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [sigma,(h.2 t ht).1,diag_parts]
    simp
  rw [S,intervalIntegral.integral_congr (g := fun _ => 2) (fun t ht => hs t ht)]
  simp


theorem single_rect {n : ℕ} (M : Mat n) (i : Fin n) :
    rect M {i} {i} = M i i • (1 : Matrix ↥({i} : Rows n) ↥({i} : Rows n) ℂ) := by
  ext j k
  have he : j = k := Subsingleton.elim _ _
  have hj : j.val = i := Finset.mem_singleton.mp j.property
  subst k
  simp [rect,hj]

theorem single_rect_norm {n : ℕ} (M : Mat n) (i : Fin n) :
    ‖rect M {i} {i}‖ = ‖M i i‖ := by
  rw [single_rect, norm_smul, norm_one, mul_one]

theorem single_rect_inv_norm {n : ℕ} (M : Mat n) (i : Fin n) (hi : M i i ≠ 0) :
    ‖(rect M {i} {i})⁻¹‖ = ‖M i i‖⁻¹ := by
  rw [single_rect]
  have hh : (M i i • (1 : Matrix ↥({i} : Rows n) ↥({i} : Rows n) ℂ))⁻¹ =
      (M i i)⁻¹ • (1 : Matrix ↥({i} : Rows n) ↥({i} : Rows n) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ hi,one_smul]
  rw [hh,norm_smul,norm_inv,norm_one,mul_one]

theorem experiment_chi (h : shearPath A u r ε) (hx : x ∈ Icc (0:ℝ) 1) :
    (experiment A ε).χ 0 x = exp (-x/ε) := by
  let V := (experiment A ε).V x
  have h₁ : V 0 0 = (exp (2*x/ε) : ℂ) := by unfold V; rw [experiment_V h hx]; rfl
  have h₂ : V 1 1 = (exp (x/ε) : ℂ) := by unfold V; rw [experiment_V h hx]; rfl
  change ‖rect V ((twoGroups 2).tailRows 0) ((twoGroups 2).tailRows 0)‖ *
    ‖(rect V ((twoGroups 2).headRows 0) ((twoGroups 2).headRows 0))⁻¹‖ = _
  rw [tail_eq,head_eq,single_rect_norm,single_rect_inv_norm _ _ (by rw [h₁]; simp),
    h₂,h₁,Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_of_nonneg (exp_pos _).le,
    ← exp_neg,← exp_add]
  congr 1
  ring

theorem single_volume {n : ℕ} (M : Mat n) (i : Fin n) :
    prefixVolume M {i} = √‖∑ k, M i k * conj (M i k)‖ := by
  rw [prefixVolume, Matrix.det_unique, Matrix.mul_apply]
  have hj : (default : ↥({i} : Rows n)).val = i :=
    Finset.mem_singleton.mp (default : ↥({i} : Rows n)).property
  simp [rows,hj]

theorem experiment_Q (A : Path 2) (ε x : ℝ) (g : Gauge) :
    let T := experiment A ε
    T.Q g (actualCap T) x =
      exp (max (T.loss g (actualCap T) 0) 0 / ε) * T.χ 0 x := by
  let T := experiment A ε
  let f := fun i => exp (max (T.loss g (actualCap T) i) 0 / ε) * T.χ i x
  change sSup {z : ℝ | ∃ i < 1, z = f i} = f 0
  have he : {z : ℝ | ∃ i < 1, z = f i} = {f 0} := by
    ext z
    simp
  rw [he,csSup_singleton]

end Shear
end Crossing
