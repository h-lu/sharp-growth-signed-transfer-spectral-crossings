module

public import Proofs.Positive
public import Proofs.PerronPower
public import Proofs.PerronRoots
public import Proofs.Periods

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem norm_vec_mono {ι : Type} [Fintype ι] {x y : Vect ι} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) :
    ‖x‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem coord_apply {r : ℕ} (i j : Fin r) : coord r j.val i = if i = j then 1 else 0 := by
  simp [coord,Fin.ext_iff]

theorem norm_coord {r k : ℕ} (h : k < r) : ‖coord r k‖ = 1 := by
  let j : Fin r := ⟨k,h⟩
  change ‖coord r j.val‖ = 1
  simp [EuclideanSpace.norm_eq,coord_apply, apply_ite norm,ite_pow]

theorem cx_pow {r : ℕ} (P : RMat r) (k : ℕ) : cx P ^ k = cx (P^k) :=
  (Matrix.map_pow P Complex.ofRealHom k).symm

namespace Perron
open Matrix
variable {r : ℕ} {P : RMat r} {v w : Fin r → ℝ} {μ : ℝ}

open Examples
variable [NeZero r] {u : ℝ → ℝ} {γ : ℝ}

def vec (w : Fin r → ℝ) : Vec r := WithLp.toLp 2 fun i => (w i : ℂ)

theorem first_vec : coord r 0 = vec (first r) := by
  ext i : 1
  change coord r (0 : Fin r).val i = _
  rw [coord_apply i (0 : Fin r)]
  simp [vec,first,Pi.single_apply,apply_ite Complex.ofReal]

omit [NeZero r] in
theorem mat_vec (P : RMat r) (w : Fin r → ℝ) :
    act (cx P) (vec w) = vec (P *ᵥ w) :=
  cxVec_act _ (WithLp.toLp 2 w)

omit [NeZero r] in
theorem vec_le (hv : 0 ≤ v) (hle : v ≤ μ • w) (hμ : 0 ≤ μ) :
    ‖vec v‖ ≤ μ * ‖vec w‖ := by
  rw [← Real.norm_of_nonneg hμ,← norm_smul]
  apply norm_vec_mono
  intro i
  change ‖(v i : ℂ)‖ ≤ ‖μ • (w i : ℂ)‖
  rw [norm_smul,Complex.norm_real, Complex.norm_real,Real.norm_of_nonneg (hv i),
    Real.norm_of_nonneg hμ]
  exact le_trans (hle i) (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hμ)

def estimates (r : ℕ) [NeZero r] (u : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    let w := act (U (gen r u) 1 t 0) (coord r 0)
    c * Real.exp (γ*t) ≤ ‖w 0‖ ∧ ‖w‖ ≤ C * Real.exp (γ*t)

theorem periodic_estimates (hc : Continuous u) (hp : Function.Periodic u 1)
    (hu : ∀ t, 0 ≤ u t) (h : cycle P)
    (hP : U (gen r u) 1 1 0 = cx P)
    (hv : ∀ i, 0 < v i) (hμ : 1 ≤ μ) (he : P *ᵥ v = μ • v) :
    estimates r u (Real.log μ) := by
  obtain ⟨c,hc',hlo⟩ := h.first_lower hv hμ he
  have hgc := gen_cont r hc
  have hgp : Function.Periodic (gen r u) 1 := fun x => congrArg (loop r) (hp x)
  have hcont := Volterra.continuous_U (hgc.intervalIntegrable (μ := volume) 0 1)
    left_mem_uIcc 1
  rw [uIcc_of_le zero_le_one] at hcont
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let b := (v 0)⁻¹ • v
  have hm : 0 < μ := by linarith
  refine ⟨c/μ, max 1 (M * ‖vec b‖), by positivity, by positivity, ?_⟩
  intro t ht
  let k := ⌊t⌋₊
  let x := t - k
  have hx : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le ht)
  have hx' : x ≤ 1 := by unfold x k;linarith [Nat.lt_floor_add_one t]
  have hs := U_cycles hgc hgp 1 hx k
  rw [show x+(k:ℝ) = t by unfold x; ring,hP,cx_pow] at hs
  dsimp only
  rw [hs,act_mul,first_vec,mat_vec]
  let w := P ^ k *ᵥ first r
  have hw : 0 ≤ w := first_nonneg.trans (h.first_order k)
  have hk : μ^k = Real.exp (Real.log μ * k) := by
    rw [mul_comm,Real.exp_nat_mul, Real.exp_log hm]
  have hlg := Real.log_nonneg hμ
  constructor
  · have hl := flow_incr hgc (fun t => loop_real _ _) (fun t => loop_pos _ (hu t)) hx hw
    rw [← cx_matRe (gen_real r hc hx),mat_vec]
    refine le_trans ?_ ((hlo k).trans ((hl 0).trans ?_))
    · rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_assoc,hk]
      apply mul_le_mul_of_nonneg_left _ hc'.le
      conv_rhs => rhs; rw [← Real.exp_log hm]
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith [show t ≤ (k:ℝ)+1 by unfold x at hx';linarith]
    · change _ ≤ ‖((_ : ℝ) : ℂ)‖
      rw [Complex.norm_real]
      exact Real.le_norm_self _
  · refine le_trans (norm_act_le _ _) ?_
    calc
      _ ≤ M * (μ^k * ‖vec b‖) :=
        mul_le_mul (hM x ⟨hx,hx'⟩) (vec_le hw (h.first_upper hv he k) (by positivity))
          (norm_nonneg _) ((norm_nonneg _).trans (hM x ⟨hx,hx'⟩))
      _ = M * ‖vec b‖ * μ^k := by ring
      _ ≤ _ := by
        rw [hk]
        exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Nat.floor_le ht) hlg)) (by positivity) (by positivity)


theorem pulse_estimates (h : pulse r u) :
    Real.log 2 ≤ pulseRate r u ∧ estimates r u (pulseRate r u) := by
  have hc := (h.1 0).continuous
  have hcy := gen_cycle r hc h.2.2.1 h.2.2.2.2.1
  obtain ⟨w,μ₀,hw,hleμ,he⟩ := hcy.eigen
  have hp := cx_matRe (gen_real r hc zero_le_one)
  have hh := spectral_max (nn_entries (fun _ => hcy.incr)) hw (by linarith : 0 ≤ μ₀) he
  rw [hp] at hh
  have heq : pulseRate r u = Real.log μ₀ := congrArg Real.log hh
  rw [heq]
  exact ⟨Real.log_le_log (by norm_num) hleμ,
    periodic_estimates hc h.2.1 h.2.2.1 hcy hp.symm hw (by linarith) he⟩

theorem unit_estimates (r : ℕ) [NeZero r] : estimates r (fun _ => 1) 1 := by
  let A := gen r (fun _ => 1)
  let T : Mat r := Matrix.of fun _ _ => 1
  have he : ∀ t, A t * T = T := by
    intro t
    ext i j : 1
    change (loop r 1 *ᵥ fun _ => (1:ℂ)) i = 1
    simp [loop_action]
  have hy : Evolves A 1 0 1 (fun x => Real.exp x • T) := by
    constructor
    · exact ac_smooth (g := fun x : ℝ => Real.exp x • T)
        (by fun_prop) (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
    · filter_upwards with x
      rw [inv_one,one_smul,mul_smul_comm,he]
      exact (Real.hasDerivAt_exp _).smul_const T
  have hc : Continuous A := gen_cont _ continuous_const
  have ha := hc.intervalIntegrable (μ := volume) 0 1
  have hx : U A 1 1 0 * T = Real.exp 1 • T := by
    apply ((evolves_U zero_le_one ha left_mem_uIcc 1).mul_const T).unique hy
      zero_le_one ha left_mem_uIcc _ right_mem_uIcc
    simp [Volterra.U_self ha left_mem_uIcc]
  have hcy := gen_cycle r (u := fun _ => 1) continuous_const (fun _ => zero_le_one) (by simp)
  have hp := cx_matRe (gen_real r (u := fun _ => 1) continuous_const zero_le_one)
  have heig : matRe r (U A 1 1 0) *ᵥ 1 = Real.exp 1 • (1 : Fin r → ℝ) := by
    ext i
    have hh := congrArg (fun B : Mat r => (B i 0).re) hx
    change (∑ j, (U A 1 1 0 i j).re * (1:ℝ)) = Real.exp 1 * 1
    simpa [T,Matrix.mul_apply,Complex.exp_re] using hh
  have hs := periodic_estimates continuous_const (fun _ => rfl)
    (fun _ => zero_le_one) hcy hp.symm (fun _ => zero_lt_one) (Real.one_le_exp (by norm_num)) heig
  rwa [Real.log_exp] at hs

end Perron
end Crossing
