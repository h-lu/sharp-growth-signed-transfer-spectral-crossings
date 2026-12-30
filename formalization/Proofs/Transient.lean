module

public import Proofs.SpinFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spin
open Real Matrix
variable {ε d s x t : ℝ}

def B : Mat 2 := !![0,2;0,-1]

theorem B_real : realMat B := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B]

theorem B_roots : roots B = ({(0:ℂ),-1} : Multiset ℂ) := by
  have h : labels B ![0,-1] := by
    rw [labels_iff_det]
    intro z
    simp [B,det_fin_two,Fin.prod_univ_two]
  rw [← h,tuple_multiset]
  simp [List.ofFn_succ]
  rfl

theorem B_alpha : alpha B 0 = 0 := by
  refine top_eq ⟨0,by simp [B_roots],rfl⟩ ?_
  intro z hz
  simp [B_roots] at hz
  rcases hz with rfl|rfl <;> norm_num

theorem B_act (ε : ℝ) :
    act (U (fun _ => B) ε 1 0) (coord 2 1) =
      (2:ℝ) • coord 2 0 + exp (-(ε⁻¹)) • (coord 2 1 - (2:ℝ) • coord 2 0) := by
  let w := (2:ℝ) • coord 2 0
  let z := coord 2 1 - w
  have hw : act B w = (0:ℝ) • w := by
    ext i : 1
    change ∑ j, B i j * w j = _
    fin_cases i <;> norm_num [w,B,coord,Fin.sum_univ_two]
  have hz : act B z = (-1:ℝ) • z := by
    ext i : 1
    change ∑ j, B i j * z j = _
    fin_cases i <;> norm_num [w,z,B,coord,Fin.sum_univ_two]
  have hy : coord 2 1 = w + z := by unfold z;abel
  calc
    _ = act (U (fun _ => B) ε 1 0) w + act (U (fun _ => B) ε 1 0) z := by
      conv_lhs => rw [hy]
      exact map_add _ _ _
    _ = _ := by rw [act_eigen_flow hw,act_eigen_flow hz]; simp [w,z,div_eq_mul_inv]

theorem B_limit :
    Tendsto (fun ε => radius (fun _ => B) ε 0 (coord 2 1) 1) (𝓝[>] 0) (𝓝 2) := by
  have h : Tendsto (fun ε => exp (-(ε⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
  have hx := (tendsto_const_nhds (x := (2:ℝ) • coord 2 0) |>.add
    (h.smul_const (coord 2 1 - (2:ℝ) • coord 2 0))).norm
  simp only [radius,B_act]
  simpa [norm_smul,norm_coord (show 0 < 2 by decide)] using hx

theorem pair_cap {A : Mat 2} {z w : ℂ} {ρ : ℝ}
    (hr : roots A = ({z,w} : Multiset ℂ)) (hd : 2*ρ < ‖z-w‖) : diskCap 1 ρ A := by
  intro y
  rw [hr,Multiset.insert_eq_cons]
  by_cases hz : ‖z-y‖ ≤ ρ
  · have hw : ¬‖w-y‖ ≤ ρ := by
      intro hw
      linarith [norm_sub_le_norm_sub_add_norm_sub z y w,norm_sub_rev y w]
    simp [hz,lt_of_not_ge hw]
  · rw [Multiset.filter_cons_of_neg (p := fun w => ‖w-y‖ ≤ ρ) (a := z) _ hz]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)

theorem B_cap : diskCap 1 (1/4) B := by
  apply pair_cap B_roots
  norm_num

theorem field_cap (ε x : ℝ) (hd : d ∈ Ioc (0:ℝ) (1/2)) : diskCap 1 (1/4) (field ε d x) := by
  refine pair_cap (field_roots ε x ⟨hd.1,by linarith [hd.2]⟩) ?_
  rw [neg_mul,sub_neg_eq_add,← two_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  norm_num
  nlinarith [sqrt_nonneg (1-d^2),sq_sqrt (show 0 ≤ 1-d^2 by nlinarith [hd.1,hd.2]),hd.1,hd.2]

theorem field_alpha (ε x : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) : alpha (field ε d x) 0 = 0 := by
  obtain ⟨z,hz,ht⟩ := (top_root (field ε d x)).1
  simp [field_roots ε x hd] at hz
  rw [← ht]
  rcases hz with rfl|rfl <;> simp

end Spin
end Crossing
