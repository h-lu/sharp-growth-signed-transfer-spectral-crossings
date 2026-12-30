module

public import Proofs.Propagation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Propagation
open Real
variable {n m j i : ℕ} {M L ρ s ε d R η K C e a b x t : ℝ}
  {A E T Y : Path n} {P : Mesh} {ζ : ℂ}

theorem taylor_tail {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : ℂ → V} {z : ℕ → V} (hf : AnalyticOnNhd ℂ f univ)
    (hz : ∀ k : ℕ, z k = (k.factorial:ℂ)⁻¹ • iteratedDeriv k f 0)
    (hs : HasSum z (f 1)) (hr : 1 < R) (hc : ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ C)
    (N : ℕ) : ‖f 1 - ∑ k ∈ Finset.range (N+1), z k‖ ≤ C/R^N/(R-1) := by
  have hp := zero_lt_one.trans hr
  have h (k : ℕ) : ‖z k‖ ≤ C/R^k := by
    have h₁ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f)
      (c := 0) (C := C) k hp (differentiableOn_univ.mp hf.differentiableOn).diffContOnCl
      (fun w hw => hc w (by rw [Metric.mem_sphere,dist_zero_right] at hw; exact hw.le))
    rw [hz,norm_smul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq
    have hk := Nat.factorial_pos k
    field_simp
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ hr)).mul_right (C/R^(N+1))
  apply (HasSum.norm_le_of_bounded ((hasSum_nat_add_iff' (N+1)).mpr hs) hg ?_).trans_eq
  · have hR : 0 < R-1 := sub_pos.mpr hr
    rw [show 1-R⁻¹ = (R-1)/R by field_simp,pow_succ]
    field_simp
  · intro i
    apply (h _).trans_eq
    rw [pow_add,inv_pow]
    field_simp

theorem tail_of_ordered (ho : ordered P A ε j x t) (hr : 1 < R)
    (hb : ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      exp (-S A j x t/ε) * ‖family P A ε j x t ζ‖ ≤ C) (N : ℕ) :
    tailError P A ε j N x t ≤ C/R^N/(R-1) := by
  let z := fun k => coefficient P A ε j k x t
  have hs : HasSum z (family P A ε j x t 1) := by
    simpa using ho.2.1 1
  have h := taylor_tail ho.1 (fun k => rfl) hs hr
    (fun ζ hζ => (le_div_iff₀' (exp_pos _)).mpr (hb ζ hζ)) N
  have he : family P A ε j x t 1 = wedge j (U A ε x t) := by
    simp [family,interp]
  rw [he] at h
  rw [tailError]
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
  rw [← mul_div_assoc,← mul_div_assoc, mul_div_cancel₀ _ (exp_pos _).ne']


theorem estimate.disk (hf : estimate P A m a b ε d C) (hp : P.onInterval a b)
    (ha : ContinuousOn A (Icc a b)) (he : 0 < ε) : diskBounds P A m ε a b C 1 d := by
  intro j hj t ht x hx R hR
  let B := C/d^(j*(m-1))*exp (C*R*d/ε)
  have h : ∀ ζ : ℂ, ‖ζ‖ ≤ R → exp (-S A j x t/ε)*‖family P A ε j x t ζ‖ ≤ B := by
    intro ζ hz
    have h1 := hf R hR ζ hz 0 (intervalIntegrable_const) j hj t ht x hx
    simp only [drive,add_zero, Pi.zero_apply,norm_zero,intervalIntegral.integral_zero,mul_zero] at h1
    apply (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans_eq
    rw [mul_left_comm,← exp_add]
    unfold B
    ring_nf
  exact ⟨h,tail_of_ordered ((expansion _ _ _ ε A P he hp ha).2 j hj t ht x hx)
    (lt_of_lt_of_le (by norm_num) hR.1) h⟩

theorem estimate.base (hf : estimate P A m a b ε d C) (hr : 2 ≤ 1/d)
    (hE : IntervalIntegrable E volume a b)
    (hj : j ∈ Icc 1 n) (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    vol j (U (A+E) ε x t) ≤ C/d^(j*(m-1)) *
      exp ((S A j x t + C*2*d + C/d^(m-1)*(∫ u in t..x, ‖E u‖))/ε) := by
  have h := hf 2 ⟨le_rfl,hr⟩ 1 (by norm_num) E hE j hj t ht x hx
  simpa only [drive,interp,one_smul,add_sub_cancel] using h

theorem vol_positive (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hj : j ≤ n) (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) (ε : ℝ) :
    0 < vol j (U A ε x t) := by
  have h := vol_mul_le (U A ε x t) (U A ε t x) j
  rw [U_mul_reverse hab hA (mem_uIcc_of_le ht.1 ht.2)
    (mem_uIcc_of_le (ht.1.trans hx.1) hx.2),vol_unit hj] at h
  apply lt_of_le_of_ne (norm_nonneg _)
  intro heq
  change 0 = vol j (U A ε x t) at heq
  rw [← heq, zero_mul] at h
  exact zero_lt_one.not_ge h

def finalCost (n m : ℕ) (C : ℝ) := 3*C + n*((m-1:ℕ):ℝ)

theorem finalCost_ge (n m : ℕ) (hC : 0 ≤ C) : C ≤ finalCost n m C := by
  unfold finalCost
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)

theorem prefactor (hC : 0 < C) (he : 0 < ε) (hd : ε ≤ d) (_hd' : d ≤ 1)
    (hlog : m = 1 ∨ ε*log (1/ε) ≤ d) (hj : j ≤ n) :
    ε * log (C/d^(j*(m-1))) + C*2*d ≤ finalCost n m C * d := by
  have hd0 := he.trans_le hd
  rcases hlog with hm|hlog
  · subst m
    simp only [finalCost, Nat.sub_self,mul_zero,pow_zero,div_one,Nat.cast_zero,add_zero]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hC) he.le,
      mul_le_mul_of_nonneg_right hd hC.le]
  have h1 := log_le_log (one_div_pos.mpr hd0) (one_div_le_one_div_of_le he hd)
  have h2 := mul_le_mul_of_nonneg_left h1 he.le
  have h3 := mul_le_mul_of_nonneg_left (h2.trans hlog) (Nat.cast_nonneg (α := ℝ) (j*(m-1)))
  have h4 := mul_le_mul_of_nonneg_right (show ((j*(m-1):ℕ):ℝ) ≤ ((n*(m-1):ℕ):ℝ) by
    exact_mod_cast Nat.mul_le_mul_right (m-1) hj) hd0.le
  have h5 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hC) he.le
  rw [log_div hC.ne' (by positivity), log_pow]
  rw [one_div,log_inv] at h3
  unfold finalCost
  push_cast [Nat.cast_mul] at h3 h4 ⊢
  linarith [mul_le_mul_of_nonneg_right hd hC.le]


theorem estimate.upper_perturbed (hf : estimate P A m a b ε d C) (hp : P.onInterval a b)
    (ha : ContinuousOn A (Icc a b)) (hC : 0 < C) (he : 0 < ε) (hd : ε ≤ d)
    (hr : 2 ≤ 1/d) (hlog : m = 1 ∨ ε*log (1/ε) ≤ d) :
    upper A ε a b (finalCost n m C) d ∧ perturbed A m ε a b (finalCost n m C) d := by
  have hd0 := he.trans_le hd
  have hd' : d ≤ 1 := by linarith [(le_div_iff₀ hd0).mp hr]
  have hi : IntervalIntegrable A volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp.le).mpr ha.integrableOn_Icc
  have hE : perturbed A m ε a b (finalCost n m C) d := by
    intro E hE
    have hE' := (intervalIntegrable_iff_integrableOn_Icc_of_le hp.le).mpr hE
    refine ⟨fundamentalMatrix n a b ε _ hp.le he (ha.integrableOn_Icc.add hE),?_⟩
    intro j hj t ht x hx
    have h₁ := hf.base hr hE' hj ht hx
    have h₂ := log_le_log (vol_positive hp.le (hi.add hE') hj.2 ht hx ε) h₁
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ he.le
    rw [mul_add,mul_div_cancel₀ _ he.ne'] at h₃
    have h₄ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (finalCost_ge n m hC.le) (pow_nonneg hd0.le (m-1)))
      (intervalIntegral.integral_nonneg (μ := volume) hx.1
        (f := fun u => ‖E u‖) (fun _ _ => norm_nonneg _))
    apply h₃.trans
    linarith [prefactor hC he hd hd' hlog hj.2]
  refine ⟨?_,hE⟩
  intro j hj t ht x hx
  simpa using (hE 0 integrableOn_zero).2 j hj t ht x hx

end Propagation
end Crossing
