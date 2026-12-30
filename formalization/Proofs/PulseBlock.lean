module

public import Proofs.LowerOps
public import Proofs.SharpData
public import Proofs.Slopes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace PulseReturn
open Examples Perron Border Real
variable {r : ℕ} {u : ℝ → ℝ} {ε d a b x t p q l m δ C c γ α : ℝ} {A : Path (r+1)}

theorem shift_injective (r : ℕ) : Function.Injective (fun i : Fin r => shift i 1) := by
  have h (i : Fin r) : (shift i 1).val = if i.val+1 = r then 0 else i.val+1 := by
    unfold shift
    split
    · rename_i hi;simp [hi]
    · exact Nat.mod_eq_of_lt (by omega)
  intro i j hij
  have hs := congrArg Fin.val hij
  simp only [h] at hs
  ext;split_ifs at hs <;> omega

theorem loop_le (r : ℕ) (ha : a ∈ Icc (0:ℝ) 1) : ‖loop r a‖ ≤ 1 := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (shift_injective r))
  apply norm_matrix_bound _ zero_le_one
  intro v
  rw [one_mul,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  conv_rhs => rw [← e.sum_comp (fun i => ‖v i‖^2)]
  apply Finset.sum_le_sum
  intro i _
  change ‖(loop r a *ᵥ v.ofLp) i‖^2 ≤ ‖v (shift i 1)‖^2
  rw [loop_action,norm_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_of_le_one_left (norm_nonneg _)
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg ha.1];exact ha.2
  · exact norm_one.le

theorem time_bound {n : ℕ} {F : Path n} (hc : Continuous F) (he : 0 < ε)
    (h : ∀ t, ‖F t‖ ≤ 1) (hx : x ≤ 0) : ‖U F ε x 0‖ ≤ exp (-x/ε) := by
  apply norm_matrix_bound _ (exp_pos _).le
  intro v
  change ‖act _ v‖ ≤ _
  by_cases hv : v = 0
  · simp [hv]
  have hl := level_bound hx hc.integrableOn_Icc (right_mem_Icc.mpr hx) hv he
    (fun t _ => h t) (right_mem_Icc.mpr hx) (left_mem_Icc.mpr hx)
  rw [sub_zero,abs_of_nonpos hx,level,level,radius,radius,U_aa,act_one] at hl
  have hp := radius_pos hx hc.integrableOn_Icc (right_mem_Icc.mpr hx)
    (left_mem_Icc.mpr hx) hv ε
  apply (log_le_log_iff hp (mul_pos (exp_pos _) (norm_pos_iff.mpr hv))).mp
  rw [log_mul (exp_pos _).ne' (norm_pos_iff.mpr hv).ne',log_exp]
  unfold radius
  apply le_of_mul_le_mul_left _ he
  rw [mul_add,mul_div_cancel₀ _ he.ne']
  linarith [(abs_le.mp hl).2]

theorem slow_eq (r : ℕ) (u : ℝ → ℝ) (ε : ℝ) :
    slowBlock r u ε = slow r u 0 (pulseScale r ε) ε := by
  funext x
  simp only [slowBlock,slow,loop,sub_zero,mul_div_assoc,mul_comm]

theorem slow_smooth (r : ℕ) (h : pulse r u) (ε : ℝ) (k : ℕ) :
    ContDiff ℝ k (slowBlock r u ε) := by
  rw [slow_eq]
  unfold slow loop
  have := h.1 k
  fun_prop

theorem pulse_scale (hr : 2 ≤ r) (ε : ℝ) : pulseScale r ε = scale r 1 ε := by
  have hr' : 1 < (r:ℝ) := by exact_mod_cast hr
  rw [pulseScale,scale,theta,ite_eq_right (show r ≠ 1 by omega),min_eq_left]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem scale_pow (r : ℕ) (he : 0 < ε) : (pulseScale r ε)^(r+1) = ε := by
  unfold pulseScale
  rw [one_div,← Nat.cast_succ]
  exact rpow_inv_natCast_pow he.le (by omega)

theorem slow_small (hr : 2 ≤ r) (h : pulse r u) :
    nearZero fun ε => ∀ x : ℝ, ‖slowBlock r u ε x‖ ≤ 1 ∧ alpha (slowBlock r u ε x) 0 ≤ 1/2 := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨M,hM⟩ := Smooth.periodic_bound zero_lt_one (F := fun t => u t • (1:Mat r))
    (fun x => congrArg (· • (1 : Mat r)) (h.2.1 x)) ((h.1 0).continuous.smul continuous_const)
  let g := fun ε => (pulseScale r ε)^r * M
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hr' : 1 ≤ r := by omega
    simpa [g,pulse_scale hr,zero_pow (NeZero.ne r)] using
      ((scale_tends hr' zero_lt_one).pow r).mul_const M
  unfold nearZero
  filter_upwards [hg.eventually_lt_const (show 0 < ((1:ℝ)/2)^r by positivity),near_pos] with ε hs he
  intro x
  let a := (pulseScale r ε)^r * u (x*pulseScale r ε/ε)
  have hd : 0 < pulseScale r ε := by unfold pulseScale;positivity
  have ha : 0 ≤ a := mul_nonneg (pow_nonneg hd.le _) (h.2.2.1 _)
  have hal : a ≤ ((1:ℝ)/2)^r := by
    refine le_trans ?_ hs.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb := hM (x*pulseScale r ε/ε) (mem_univ _)
    rwa [norm_smul,Real.norm_of_nonneg (h.2.2.1 _),norm_one,mul_one] at hb
  have hb := loop_alpha (r := r) (show 0 ≤ a^((r:ℝ)⁻¹) by positivity)
  rw [rpow_inv_natCast_pow ha (NeZero.ne r)] at hb
  refine ⟨loop_le r ⟨ha,hal.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩,?_⟩
  change alpha (loop r a) 0 ≤ _
  rw [hb]
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (NeZero.ne r)).mp
  rwa [rpow_inv_natCast_pow ha (NeZero.ne r)]


theorem slow_regular (hr : 2 ≤ r) (h : pulse r u) :
    ∃ M > (0:ℝ), nearZero fun ε => ∀ a b : ℝ, a < b →
      cs 0 1 M a b (slowBlock r u ε) := by
  let G : Path r := fun x => u x • closing r
  have hp : Function.Periodic G 1 := fun t => congrArg (· • closing r) (h.2.1 t)
  have hv : ContDiff ℝ 2 G := by
    have hk : ContDiff ℝ 2 u := by simpa using h.1 2
    exact hk.smul contDiff_const
  obtain ⟨M,hM,hm⟩ := Smooth.periodic_regular zero_lt_one hp hv (show (1:ℝ) ∈ Ioc 0 2 by norm_num)
  refine ⟨‖jordan r‖+M,by positivity,?_⟩
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  intro a b hab
  have hd : 0 < pulseScale r ε := by rw [pulse_scale hr];exact scale_pos _ _ he
  have hh : ε / pulseScale r ε ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos he hd,(div_le_one hd).mpr (by rw [pulse_scale hr];exact eps_le_scale (by omega) zero_lt_one he he'.le)⟩
  have heq : slowBlock r u ε = (fun _ => jordan r) +
      Smooth.rescale (ε/pulseScale r ε) 1 0 G := by
    funext x
    have hp' : ε/pulseScale r ε = (pulseScale r ε)^r :=
      (div_eq_iff hd.ne').mpr (by rw [← pow_succ,scale_pow r he])
    simp only [Pi.add_apply,slowBlock,Smooth.rescale,G,smul_smul,rpow_one,
      sub_zero,div_div_eq_mul_div]
    rw [hp']
  have hj : regular 1 ‖jordan r‖ a b (fun _ => jordan r) := by
    simp [regular,cs,contDiffOn_const];intros;positivity
  rw [heq]
  simpa [regular] using hj.add (hm _ hh a b 0 hab) hab

theorem estimates (hr : 2 ≤ r) (h : pulse r u) :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ nearZero fun ε =>
      (∀ x ∈ Icc (0:ℝ) 1,
        |level (slowBlock r u ε) ε 0 (coord r 0) x - pulseRate r u*pulseScale r ε*x| ≤ M*ε ∧
        |S (slowBlock r u ε) 1 x 0 - pulseAverage r u*pulseScale r ε*x| ≤ M*ε) ∧
      ‖U (slowBlock r u ε) ε 1 0‖ ≤ exp (K*pulseScale r ε/ε) := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨M,hM,hm⟩ := Sharp.pulse_bounds h
  obtain ⟨L,hL,hl⟩ := slow_regular hr h
  obtain ⟨C,hC,hc⟩ := growthUpper r r 1 L 1 1 ⟨by omega,le_rfl,zero_lt_one,by norm_num,
    hL.le,zero_le_one,zero_lt_one⟩
  have hr' : 1 ≤ r := by omega
  have ha := (Sharp.pulse_gap hr h).1
  refine ⟨M,C+M+pulseAverage r u,hM,by positivity,?_⟩
  unfold nearZero at *
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    (scale_tends hr' zero_lt_one).eventually_lt_const zero_lt_one,hl,hc] with ε he he' hd hl hc
  have hd' : pulseScale r ε ∈ Ioc (0:ℝ) 1 := by
    rw [pulse_scale hr];exact ⟨scale_pos _ _ he,hd.le⟩
  have hg := fun x (hx : x ∈ Icc (0:ℝ) 1) => hm 0 x (pulseScale r ε) ε hx.1 hd' he
  simp only [sub_zero,← slow_eq] at hg
  refine ⟨hg,?_⟩
  have hu := (hc 0 1 (slowBlock r u ε) ⟨zero_le_one,by norm_num,
      by simpa [regular] using hl _ _ zero_lt_one,fun x _ z =>
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans (roots_card _).le⟩).2.1
    1 ⟨le_rfl,hr'⟩ 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  have hv := Propagation.vol_positive zero_le_one
    ((slow_smooth r h ε 0).continuous.intervalIntegrable _ _) hr'
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ε
  rw [vol_first] at hv
  simp only [growth,vol_first,← pulse_scale hr] at hu
  rw [← log_le_iff_le_exp hv,le_div_iff₀ he]
  have he'' : ε ≤ pulseScale r ε := by rw [pulse_scale hr];exact eps_le_scale hr' zero_lt_one he he'.le
  nlinarith [(abs_le.mp (hg 1 (right_mem_Icc.mpr zero_le_one)).2).2]

end PulseReturn
end Crossing
