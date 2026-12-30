module

import Proofs.Unused
public import Proofs.Transient
public import Proofs.Power
public import Proofs.One

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spin
open Real Matrix
variable {ε d s x t : ℝ}

def exemplar (s ε : ℝ) := if s ≤ 1 then field ε (scale 1 s ε) else fun _ => B

theorem small_d (hs : 0 < s) :
    nearZero fun ε => 0 < ε ∧ ε ≤ 1 ∧ scale 1 s ε ∈ Ioc (0:ℝ) (1/2) := by
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    (scale_tends le_rfl hs).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
    with ε he he' hd
  exact ⟨he,he'.le,scale_pos _ _ he,hd.le⟩

theorem good (hs : s ∈ Ioc (0:ℝ) 2) :
    ∃ M > (0:ℝ), nearZero fun ε => admissible 1 s M 1 (1/4) 0 1 (exemplar s ε) := by
  by_cases h : s ≤ 1
  · obtain ⟨M,hM,hreg⟩ := field_reg hs
    refine ⟨M,hM,?_⟩
    unfold nearZero
    filter_upwards [small_d hs.1] with ε he
    rw [exemplar,ite_eq_left h]
    refine ⟨zero_le_one,by norm_num,?_,fun t _ => field_cap _ _ he.2.2⟩
    rw [scale_of_simple,min_eq_left h]
    exact hreg _ ⟨he.1,he.2.1⟩
  · obtain ⟨M,hM,hreg⟩ := Smooth.fixed_regular (F := fun _ => B) contDiff_const zero_lt_one hs
    refine ⟨M,hM,Eventually.of_forall fun ε => ?_⟩
    rw [exemplar,ite_eq_right h]
    exact ⟨zero_le_one,by norm_num,hreg, fun _ _ => B_cap⟩

theorem growth_coord {n k : ℕ} {A : Path n} (hk : k < n) (he : 0 < ε)
    (hc : Continuous A) : level A ε 0 (coord n k) 1 ≤ growth A ε 1 1 0 := by
  have hv := norm_ne_zero_iff.mp ((norm_coord hk).trans_ne one_ne_zero)
  have hp := radius_pos zero_le_one hc.integrableOn_Icc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hv ε
  rw [growth,level,vol_first]
  exact mul_le_mul_of_nonneg_left (log_le_log hp (by
    simpa [radius,norm_coord hk] using norm_act_le (U A ε 1 0) (coord n k))) he.le

theorem sharp_pair (hs : s ∈ Ioc (0:ℝ) 2) :
    ∃ c > (0:ℝ), nearZero fun ε =>
      (∀ t, realMat (exemplar s ε t)) ∧ sharp (exemplar s ε) ε c (scale 1 s ε) 1 1 0 := by
  by_cases h : s ≤ 1
  · refine ⟨1,zero_lt_one,?_⟩
    unfold nearZero
    filter_upwards [small_d hs.1] with ε he
    have hd : scale 1 s ε ∈ Ioo (0:ℝ) 1 := ⟨he.2.2.1,by linarith [he.2.2.2]⟩
    rw [exemplar,ite_eq_left h]
    refine ⟨field_real _ _,?_⟩
    have hz : S (field ε (scale 1 s ε)) 1 1 0 = 0 := by
      simp [S,sigma_one,field_alpha _ _ hd]
    rw [sharp,hz,sub_zero,one_mul]
    exact (field_level he.1 _).symm.le.trans
      (growth_coord (by decide : 0 < 2) he.1 (field_cont _ _))
  · refine ⟨log (3/2),log_pos (by norm_num),?_⟩
    unfold nearZero
    filter_upwards [near_pos,B_limit.eventually_const_lt (show (3:ℝ)/2 < 2 by norm_num)]
      with ε he hb
    rw [exemplar,ite_eq_right h,scale_of_simple,min_eq_right (le_of_not_ge h),rpow_one]
    refine ⟨fun _ => B_real,?_⟩
    have hz : S (fun _ => B) 1 1 0 = 0 := by simp [S,sigma_one,B_alpha]
    rw [sharp,hz,sub_zero,mul_comm]
    exact (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) hb.le) he.le).trans
      (growth_coord (by decide : 1 < 2) he continuous_const)

theorem lower (hs : s ∈ Ioc (0:ℝ) 2) : lowerFamily 2 1 1 s := by
  obtain ⟨M,hM,ha⟩ := good hs
  obtain ⟨c,hc,hb⟩ := sharp_pair hs
  exact ⟨exemplar s,0,1,M,1,1/4,c,⟨le_rfl,by decide,hs.1,hs.2,hM.le,zero_le_one,
    by norm_num⟩,zero_lt_one,hc,ha.and (hb.mono fun ε h => ⟨fun x _ => h.1 x,h.2⟩)⟩

end Spin

namespace Support
theorem simpleWitnesses (s : ℝ) (hs : s ∈ Ioc 0 2) :
    let J := rotationUnit 2 0
    let D : Mat 2 := !![1,0;0,-1]
    let F := fun ε d x : ℝ =>
      J + d • (NormedSpace.exp ((x/ε) • J) * D * NormedSpace.exp ((-x/ε) • J))
    let B : Path 2 := unusedAt 3391868488 125 => !![0,2;0,-1]
    (∀ ε > (0 : ℝ), ∀ d ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, roots (F ε d x) =
        ({Complex.I * (Real.sqrt (1-d^2) : ℂ), -Complex.I * (Real.sqrt (1-d^2) : ℂ)} : Multiset ℂ)) ∧
      level (F ε d) ε 0 (coord 2 0) 1 = d) ∧
    (∃ M ρ : ℝ, 0 < ρ ∧ nearZero fun ε =>
      admissible 1 s M 1 ρ 0 1 (if s ≤ 1 then F ε (scale 1 s ε) else B)) ∧
    alpha (B 0) 0 = 0 ∧
    Tendsto (fun ε => radius B ε 0 (coord 2 1) 1) (𝓝[>] 0) (𝓝 2) := by
  dsimp only
  simp only [neg_div]
  obtain ⟨M,_,h⟩ := Spin.good hs
  exact ⟨fun ε he d hd => ⟨fun x _ => Spin.field_roots _ _ hd,Spin.field_level he d⟩,
    ⟨M,1/4,by norm_num,h⟩,Spin.B_alpha,Spin.B_limit⟩

end Support
end Crossing
