module

public import Proofs.One
public import Proofs.Slopes
public import Proofs.Hit
public import Proofs.Degree

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section Parameters
variable {n m : ℕ} {s M L ρ a b : ℝ} {A : Path n}

theorem regular.continuous (h : regular s M a b A) : ContinuousOn A (Icc a b) := by
  unfold regular at h
  split at h <;> exact h.1.continuousOn

theorem regular.bound (h : regular s M a b A) (x : ℝ) (hx : x ∈ Icc a b) : ‖A x‖ ≤ M := by
  unfold regular at h
  split at h <;> simpa only [iteratedDerivWithin_zero] using h.2.1 0 (Nat.zero_le _) x hx

theorem admissible.int (h : admissible m s M L ρ a b A) :
    IntegrableOn A (Icc a b) := h.2.2.1.continuous.integrableOn_Icc

theorem parameters.pos (h : parameters n m s M L ρ) : 1 ≤ n := h.1.trans h.2.1

theorem parameters.bounds (h : parameters n m s M L ρ) : 0 ≤ M ∧ 0 ≤ L ∧ 0 < ρ :=
  h.2.2.2.2

end Parameters

section Relative
variable {ι : Type} [Fintype ι] {u v : Vect ι} {δ : ℝ}

@[simp] theorem unit_norm (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem norm_smul_unit (v : Vect ι) : ‖v‖ • unit v = v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

theorem unit_distance (hu : u ≠ 0) (hv : v ≠ 0) (he : ‖u-v‖ ≤ δ * ‖v‖) :
    ‖unit u - unit v‖ ≤ 2*δ := by
  have hh := abs_norm_sub_norm_le v u
  rw [norm_sub_rev] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [← Real.norm_of_nonneg (norm_nonneg v), ← norm_smul, smul_sub, norm_smul_unit]
  apply (norm_sub_le_norm_sub_add_norm_sub _ u v).trans
  have h1 : ‖‖v‖ • unit u - u‖ = |‖v‖ - ‖u‖| := by
    conv_lhs => rhs; rhs; rw [← norm_smul_unit u]
    rw [← sub_smul, norm_smul, unit_norm hu, mul_one, Real.norm_eq_abs]
  rw [Real.norm_of_nonneg (norm_nonneg _), h1]
  linarith

theorem relative_geometry (hv : v ≠ 0) (hd : 2*δ ≤ 1) (he : ‖u-v‖ ≤ δ * ‖v‖) :
    u ≠ 0 ∧ ‖unit u - unit v‖ ≤ 2*δ ∧ |Real.log ‖u‖ - Real.log ‖v‖| ≤ 2*δ := by
  have hp := norm_pos_iff.mpr hv
  obtain ⟨h1,h2⟩ := log_enclosure hp (show 2 * (δ * ‖v‖) ≤ ‖v‖ by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hp.le hd)
    ((abs_norm_sub_norm_le u v).trans he)
  have h3 := norm_pos_iff.mp h1
  rw [← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h2
  exact ⟨h3,unit_distance h3 hv he,h2⟩

end Relative

variable {n m : ℕ} {s M L ρ a b ε K C d : ℝ} {A : Path n} {P : Mesh}

theorem degree_hit_of_bound (hp : parameters n m s M L ρ) (h : admissible m s M L ρ a b A)
    (he : 0 < ε) (hd : 2 * Real.exp (-K / ε) ≤ 1)
    (hb : degreesBound P A ε a b K C d) : degreeHit P A ε a b K M C := by
  let N := longDegree C ε
  let δ := Real.exp (-K / ε)
  let e := 2 * ε * δ
  have ep : 0 ≤ e := by unfold e δ; positivity
  have ha := left_mem_Icc.mpr h.1
  intro v hv
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  let f := level A ε a v
  let g := approxLevel P A ε a N v
  have h1 := fun (x : ℝ) (hx : x ∈ Icc a b) =>
    relative_geometry (act_U_ne h.1 h.int ha hx hv' ε) hd (degree_one_error hb hp.pos ha hx v)
  have h2 : approx a b e f g := by
    intro x hx
    dsimp [g,approxLevel,f,level,radius]
    rw [← mul_sub, abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (h1 x hx).2.2 he.le).trans_eq (by unfold e δ; ring)
  refine ⟨fun x hx => ⟨(h1 x hx).1,(h1 x hx).2.1⟩,h2,?_⟩
  intro a₀ hentry
  have hbr := (levelBracket A ε a a₀ b v he h.int hentry).2.2.2
  have hsub := Icc_subset_Icc_left (b := b) hentry.1.le
  refine ⟨hbr g e ep (fun _ hx => h2 _ (hsub hx)),?_⟩
  intro Δ sample hΔ hs
  have hm := hp.bounds.1
  have hh : approx a₀ b (e+M*Δ) f (g ∘ sample) := by
    intro x hx
    obtain ⟨hy,hy'⟩ := hs x hx
    apply (abs_sub_le (g (sample x)) (f (sample x)) (f x)).trans
    exact add_le_add (h2 _ hy) ((level_bound h.1 h.int ha hv' he h.2.2.1.bound (hsub hx) hy).trans
      (mul_le_mul_of_nonneg_left hy' hm))
  exact ⟨hh,hbr _ _ (by positivity) hh⟩

theorem near_exp_half (hK : 0 < K) : nearZero fun ε => 2 * Real.exp (-K/ε) ≤ 1 := by
  unfold nearZero
  filter_upwards [near_pos, eps_tends.eventually (gt_mem_nhds hK)] with ε he h
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  have h1 : 1 ≤ K/ε := (one_le_div he).mpr (le_of_lt h)
  exact le_trans (by linarith) (Real.add_one_le_exp (K/ε))

end Crossing
