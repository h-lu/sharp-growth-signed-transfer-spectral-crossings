module

public import Proofs.PartialGrowth

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

theorem logWeight_mono (he : 0 < ε) (hr : 0 ≤ r) (hrs : r ≤ s) :
    logWeight ε r ≤ logWeight ε s := by
  by_cases h : r = 0
  · simp [logWeight,h]
  have hp := hr.lt_of_ne (Ne.symm h)
  rw [logWeight,ite_eq_right h,logWeight,ite_eq_right (hp.trans_le hrs).ne',EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_left (log_le_log hp hrs) he.le

theorem logWeight_offset (he : 0 < ε) (r a : ℝ) :
    logWeight ε r - (a : EReal) = logWeight ε (exp (-(a/ε))*r) := by
  by_cases h : r = 0
  · simp [h,logWeight]
  rw [logWeight,ite_eq_right h,logWeight,ite_eq_right (mul_ne_zero (exp_pos _).ne' h),← EReal.coe_sub,
    log_mul (exp_pos _).ne' h,log_exp,mul_add,mul_neg,mul_div_cancel₀ _ he.ne']
  congr 1
  ring

theorem norm_vec_from_entries {ι : Type} [Fintype ι] {v : Vect ι} (hk : 0 ≤ K)
    (h : ∀ i, ‖v i‖ ≤ K) :
    ‖v‖ ≤ (Fintype.card ι + 1 : ℝ) * K := by
  rw [EuclideanSpace.norm_eq]
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have hb := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖v i‖^2) (K^2)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  rw [Finset.card_univ,nsmul_eq_mul] at hb
  refine hb.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card ι))])
    (sq_nonneg _)

theorem act_rows_le (Z : Mat n) (I : Rows n) (v : Vec n) :
    ‖act (rows Z I) v‖ ≤ ‖act Z v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply sqrt_le_sqrt
  change ∑ i : I, ‖act Z v i.val‖ ^ 2 ≤ ∑ i, ‖act Z v i‖ ^ 2
  rw [Finset.sum_coe_sort I (fun i => ‖act Z v i‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)

theorem extremal_row (hg : G.valid) (Z : Mat n) (v : Vec n) :
    ∃ i < G.count, (∀ j < G.count, ‖act (rows Z (G.part j)) v‖ ≤ ‖act (rows Z (G.part i)) v‖) ∧
      ‖act Z v‖ ≤ (n+1 : ℝ) * ‖act (rows Z (G.part i)) v‖ := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range G.count)
    (fun j => ‖act (rows Z (G.part j)) v‖) (Finset.nonempty_range_iff.mpr hg.card_pos.ne')
  refine ⟨i,Finset.mem_range.mp hi,fun _ hj => hm _ (Finset.mem_range.mpr hj),?_⟩
  simpa only [Fintype.card_fin] using norm_vec_from_entries (v := act Z v)
    (norm_nonneg (act (rows Z (G.part i)) v)) (fun j =>
      (PiLp.norm_apply_le (act (rows Z (G.part (G.group j))) v)
        ⟨j,Groups.mem_part.mpr rfl⟩).trans (hm _ (Finset.mem_range.mpr (hg.group_lt j))))


theorem finiteError.change {z : EReal} (h : finiteError z y a) (hxy : |x-y| ≤ b)
    (hc : a+b ≤ c) : finiteError z x c := by
  obtain ⟨v,he,hv⟩ := h
  rw [abs_sub_comm] at hxy
  exact ⟨_,he,(abs_sub_le _ y _).trans ((add_le_add hv hxy).trans hc)⟩

theorem finite_rows (hg : G.valid) (he : 0 < ε) (hz : Z.det ≠ 0) {v : Vec n} (hv : v ≠ 0) :
    finiteError (sSup {z : EReal | ∃ i < G.count, z = logWeight ε ‖act (rows Z (G.part i)) v‖})
      (ε*log ‖act Z v‖) ((n+1 : ℝ)*ε) := by
  obtain ⟨i,hi,hm,ha⟩ := extremal_row hg Z v
  have hp := norm_pos_iff.mpr (Spectral.act_nonzero hz hv)
  let u := ‖act (rows Z (G.part i)) v‖
  have hu : 0 < u := pos_of_mul_pos_right (hp.trans_le ha) (by positivity)
  refine ⟨ε*log u,?_,?_⟩
  · rw [show (↑(ε*log u) : EReal) = logWeight ε u by rw [logWeight,ite_eq_right hu.ne']]
    apply IsGreatest.csSup_eq
    refine ⟨⟨i,hi,rfl⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact logWeight_mono he (norm_nonneg _) (hm _ hj)
  have h₁ := log_le_log hu (act_rows_le Z (G.part i) v)
  have h₂ := log_le_log hp ha
  rw [log_mul (by positivity) hu.ne'] at h₂
  have h₃ := le_exp_above (n+1)
  have h₄ := (log_le_iff_le_exp (by positivity : (0:ℝ) < n+1)).mpr h₃
  rw [← mul_sub,abs_mul,abs_of_pos he,mul_comm (n+1 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ he.le
  change log ‖act Z v‖ ≤ log (n+1) + log u at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

end Crossing

