module

public import Proofs.Relative

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {s t M N a b h y : ℝ} {F G : Path n}

theorem cs.add {k : ℕ} (hf : cs k s M a b F) (hg : cs k s N a b G) (hab : a < b) :
    cs k s (M+N) a b (F+G) := by
  have he (j) (hj : j ≤ k) (x) (hx : x ∈ Icc a b) :=
    iteratedDerivWithin_add (n := j) hx (uniqueDiffOn_Icc hab)
      ((hf.1.of_le (by exact_mod_cast hj)) x hx) ((hg.1.of_le (by exact_mod_cast hj)) x hx)
  refine ⟨hf.1.add hg.1,?_,?_⟩
  · intro j hj x hx
    rw [he _ hj _ hx]
    exact (norm_add_le _ _).trans (add_le_add (hf.2.1 j hj x hx) (hg.2.1 j hj x hx))
  · intro x hx y hy
    rw [he _ le_rfl _ hx,he _ le_rfl _ hy,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.2.2 x hx y hy) (hg.2.2 x hx y hy))

theorem regular.add (hf : regular s M a b F) (hg : regular s N a b G) (hab : a < b) :
    regular s (M+N) a b (F+G) := by
  unfold regular at *
  split_ifs at * <;> exact cs.add hf hg hab

theorem cs.mono {k : ℕ} (hf : cs k s M a b F) (hle : M ≤ N) : cs k s N a b F :=
  ⟨hf.1,fun j hj x hx => (hf.2.1 j hj x hx).trans hle,fun x hx y hy =>
    (hf.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

theorem regular.mono (hf : regular s M a b F) (hle : M ≤ N) : regular s N a b F := by
  unfold regular at *
  split_ifs at * <;> exact cs.mono hf hle

namespace Smooth

variable {D : Set ℝ}

/-- Bounded function and derivative on the same convex region. -/
def bound (D : Set ℝ) (M : ℝ) (F : Path n) :=
  ∀ x ∈ D, ‖F x‖ ≤ M ∧ ‖deriv F x‖ ≤ M

theorem bound.holder (hF : bound D M F) (hC : Convex ℝ D) (hf : Differentiable ℝ F)
    (hs : s ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    ‖F x - F y‖ ≤ 2*M * |x-y|^s := by
  rcases lt_trichotomy |x-y| 1 with h | h | h
  · by_cases hz : x = y
    · subst x;simp [Real.zero_rpow hs.1.ne']
    have ht := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hz)) h.le hs.2
    rw [Real.rpow_one] at ht
    have hh := hC.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf t) (fun t ht => (hF t ht).2) hy hx
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul (by linarith) ht (abs_nonneg _) (by positivity))
  · rw [h,Real.one_rpow,mul_one,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hF x hx).1 (hF y hy).1)
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h.le hs.1.le))
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hF x hx).1 (hF y hy).1)

def rescale (h s y : ℝ) (F : Path n) : Path n :=
  fun x => h^s • F ((x-y)/h)

theorem rescale_bound (hF : bound D M F) (hM : 0 ≤ M) (hh : h ∈ Ioc (0:ℝ) 1)
    (hs : 0 ≤ s) {x : ℝ} (hx : (x-y)/h ∈ D) :
    ‖rescale h s y F x‖ ≤ 2*M := by
  rw [rescale,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hh.1.le _)]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hh.1.le hh.2 hs)).trans
    (hF _ hx).1).trans (by linarith)

theorem rescale_holder (hF : bound D M F) (hC : Convex ℝ D) (hf : Differentiable ℝ F)
    (hs : s ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M) (hh : 0 < h)
    {x z : ℝ} (hx : (x-y)/h ∈ D) (hz : (z-y)/h ∈ D) :
    ‖rescale h s y F x - rescale h s y F z‖ ≤ 2*M * |x-z|^s := by
  unfold rescale
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (hF.holder hC hf hs hM hx hz) (by positivity))
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh,Real.div_rpow (abs_nonneg _) hh.le]
  exact le_of_eq (by field_simp)


theorem rescale_deriv (hf : Differentiable ℝ F) (hh : 0 < h) (s x y : ℝ) :
    HasDerivAt (rescale h s y F) (rescale h (s-1) y (deriv F) x) x := by
  let g := fun x => (x-y)/h
  have hg : HasDerivAt g (1/h) x := ((hasDerivAt_id' x).sub_const y).div_const h
  have hx := (((hf (g x)).hasDerivAt.scomp x hg).const_smul (h^s))
  rw [smul_smul,← mul_div_assoc,mul_one] at hx
  unfold rescale
  rw [Real.rpow_sub hh,Real.rpow_one]
  exact hx

theorem rescale_low (hF : bound D M F) (hC : Convex ℝ D) (hf : Differentiable ℝ F)
    (hs : s ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M) (hh : h ∈ Ioc (0:ℝ) 1)
    (hd : ∀ x ∈ Icc a b, (x-y)/h ∈ D) : cs 0 s (2*M) a b (rescale h s y F) := by
  have hc : Continuous (rescale h s y F) := by
    unfold rescale
    exact (hf.continuous.comp ((continuous_id'.sub (continuous_const (y := y))).div_const h)).const_smul (h^s)
  refine ⟨by simpa using hc.continuousOn,?_,?_⟩
  · intro l hl x hx
    rw [Nat.eq_zero_of_le_zero hl,iteratedDerivWithin_zero]
    exact rescale_bound hF hM hh hs.1.le (hd _ hx)
  · rw [iteratedDerivWithin_zero]
    exact fun _ hx _ hz => rescale_holder hF hC hf hs hM hh.1 (hd _ hx) (hd _ hz)

theorem deriv_c1 (hf : ContDiff ℝ 2 F) : ContDiff ℝ 1 (deriv F) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (by rw [one_add_one_eq_two];exact hf)).2.2

theorem rescale_regular (hF : bound D M F) (hF' : bound D M (deriv F))
    (hC : Convex ℝ D) (hf : ContDiff ℝ 2 F) (hs : s ∈ Ioc (0:ℝ) 2) (hM : 0 ≤ M)
    (hh : h ∈ Ioc (0:ℝ) 1) (hab : a < b) (hd : ∀ x ∈ Icc a b, (x-y)/h ∈ D) :
    regular s (2*M) a b (rescale h s y F) := by
  have hdf := hf.differentiable (by norm_num)
  unfold regular
  split
  · rename_i hl
    exact rescale_low hF hC hdf ⟨hs.1,hl⟩ hM hh hd
  rename_i hl
  have ht : s-1 ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith [hs.2]
  have h1 : ContDiff ℝ 1 F := hf.of_le (by norm_num)
  have hc : ContDiff ℝ 1 (rescale h s y F) := by
    unfold rescale
    exact (contDiff_const (c := h^s)).smul (h1.comp ((contDiff_id.sub (contDiff_const (c := y))).div_const h))
  have he (x) (hx : x ∈ Icc a b) : iteratedDerivWithin 1 (rescale h s y F) (Icc a b) x =
      rescale h (s-1) y (deriv F) x := by
    rw [iteratedDerivWithin_one]
    exact (rescale_deriv hdf hh.1 s x y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
  refine ⟨by simpa using hc.contDiffOn,?_,?_⟩
  · intro k hk x hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [iteratedDerivWithin_zero]
      exact rescale_bound hF hM hh hs.1.le (hd _ hx)
    · rw [he _ hx]
      exact rescale_bound hF' hM hh ht.1.le (hd _ hx)
  · intro x hx z hz
    rw [he _ hx,he _ hz]
    exact rescale_holder hF' hC ((deriv_c1 hf).differentiable one_ne_zero) ht hM hh.1
      (hd _ hx) (hd _ hz)


theorem bound_three (hF : ContDiff ℝ 2 F)
    (get : ∀ G : Path n, Continuous G →
      G ∈ ({F,deriv F,deriv (deriv F)} : Set (Path n)) → ∃ M, ∀ x ∈ D, ‖G x‖ ≤ M) :
    ∃ M > (0:ℝ), bound D M F ∧ bound D M (deriv F) := by
  obtain ⟨K,hK⟩ := get F hF.continuous (by simp)
  obtain ⟨L,hL⟩ := get (deriv F) (deriv_c1 hF).continuous (by simp)
  obtain ⟨N,hN⟩ := get (deriv (deriv F)) ((deriv_c1 hF).continuous_deriv le_rfl) (by simp)
  refine ⟨max 1 (max K (max L N)),by positivity,?_,?_⟩
  · intro x hx
    constructor <;> grind
  · intro x hx
    constructor <;> grind

theorem fixed_regular (hF : ContDiff ℝ 2 F) (hab : a < b) (hs : s ∈ Ioc (0:ℝ) 2) :
    ∃ M > (0:ℝ), regular s M a b F := by
  obtain ⟨M,hM,h1,h2⟩ := bound_three (D := Icc a b) hF (fun _ hc _ =>
    isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn)
  refine ⟨2*M,by positivity,?_⟩
  have he := rescale_regular h1 h2 (convex_Icc _ _) hF hs hM.le
    (h := 1) ⟨zero_lt_one,le_rfl⟩ (y := 0) hab (fun _ hx => by simpa)
  simpa [show rescale 1 s 0 F = F by ext; simp [rescale]] using he

theorem periodic_deriv (hp : Function.Periodic F t) : Function.Periodic (deriv F) t := by
  intro x
  rw [← deriv_comp_add_const,show (fun u => F (u+t)) = F from funext hp]

theorem periodic_bound (ht : 0 < t) (hp : Function.Periodic F t) (hc : Continuous F) :
    ∃ M, ∀ x ∈ (univ : Set ℝ), ‖F x‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 (0+t)))
  refine ⟨M,?_⟩
  intro x _
  obtain ⟨z,hz,he⟩ := hp.exists_mem_Ico ht x 0
  rw [he]
  exact hM z (Ico_subset_Icc_self hz)

theorem periodic_regular (ht : 0 < t) (hp : Function.Periodic F t) (hF : ContDiff ℝ 2 F)
    (hs : s ∈ Ioc (0:ℝ) 2) :
    ∃ M > (0:ℝ), ∀ h ∈ Ioc (0:ℝ) 1, ∀ (a b y : ℝ), a < b →
      regular s M a b (rescale h s y F) := by
  have get : ∀ G : Path n, Continuous G →
      G ∈ ({F,deriv F,deriv (deriv F)} : Set (Path n)) →
        ∃ M, ∀ x ∈ (univ : Set ℝ), ‖G x‖ ≤ M := by
    intro G hc hG
    simp only [mem_insert_iff,mem_singleton_iff] at hG
    rcases hG with rfl|rfl|rfl
    · exact periodic_bound ht hp hc
    · exact periodic_bound ht (periodic_deriv hp) hc
    · exact periodic_bound ht (periodic_deriv (periodic_deriv hp)) hc
  obtain ⟨M,hM,h1,h2⟩ := bound_three hF get
  exact ⟨2*M,by positivity,fun h hh a b y hab =>
    rescale_regular h1 h2 convex_univ hF hs hM.le hh hab (fun _ _ => mem_univ _)⟩

end Smooth
end Crossing
