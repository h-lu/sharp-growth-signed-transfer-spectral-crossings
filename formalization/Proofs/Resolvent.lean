module

public import Proofs.PairAlong

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m : ℕ} {B Y : Mat n} {ρ h M : ℝ} {z : ℂ}

theorem spectral_product_bound (s : Multiset ℂ) (hρ : 0 < ρ)
    (hh : 0 < h) (ha : ∀ w ∈ s, h ≤ ‖z-w‖) :
    (min ρ 1)^s.card * h^(s.filter fun w => ‖w-z‖ ≤ ρ).card ≤
      ‖(s.map fun w => z - w).prod‖ := by
  have hr : 0 ≤ min ρ 1 := by positivity
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have hb := ha w (Multiset.mem_cons_self _ _)
    have ht := ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    by_cases hw : ‖w-z‖ ≤ ρ
    · rw [Multiset.filter_cons_of_pos (p := fun a => ‖a-z‖ ≤ ρ) (a := w) s hw, Multiset.card_cons, pow_succ, mul_mul_mul_comm,
        mul_comm ‖z-w‖]
      exact mul_le_mul ht ((mul_le_of_le_one_left hh.le (min_le_right _ _)).trans hb)
        (by positivity) (norm_nonneg _)
    · rw [Multiset.filter_cons_of_neg (p := fun a => ‖a-z‖ ≤ ρ) (a := w) s hw, mul_right_comm, mul_comm ‖z-w‖]
      have he : min ρ 1 ≤ ‖z-w‖ := by
        rw [norm_sub_rev]
        exact (min_le_left _ _).trans (not_le.mp hw).le
      exact mul_le_mul ht he hr (norm_nonneg _)

theorem determinant_lower (hρ : 0 < ρ) (hc : diskCap m ρ B)
    (hh : 0 < h) (h1 : h ≤ 1) (ha : away B z h) :
    (min ρ 1)^n * h^m ≤ ‖(z • (1 : Mat n) - B).det‖ := by
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots, B.charpoly_monic.leadingCoeff, one_mul]
  refine le_trans ?_ (spectral_product_bound (roots B) hρ hh ha)
  rw [roots_card]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le h1 (hc z)) (by positivity)

theorem det_ne_of_away (hh : 0 < h) (ha : away B z h) :
    (z • (1 : Mat n) - B).det ≠ 0 := by
  intro he
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly] at he
  have hz : z ∈ roots B := (Polynomial.mem_roots B.charpoly_monic.ne_zero).mpr he
  have h' := ha z hz
  rw [sub_self, norm_zero] at h'
  exact hh.not_ge h'

theorem resolvent_far [NeZero n] (hB : ‖B‖ ≤ M) (hz : M + 1 ≤ ‖z‖)
    (hd : (z • (1 : Mat n) - B).det ≠ 0) : ‖resolvent B z‖ ≤ 1 := by
  let R := resolvent B z
  have he : z • R = 1 + B * R := by
    have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
    rw [Matrix.sub_mul, smul_mul_assoc, one_mul] at h
    exact sub_eq_iff_eq_add.mp h
  have h' := norm_add_le (1 : Mat n) (B * R)
  rw [← he, norm_smul, norm_one] at h'
  change ‖R‖ ≤ 1
  linarith [norm_mul_le B R, mul_le_mul_of_nonneg_right hB (norm_nonneg R),
    mul_le_mul_of_nonneg_right hz (norm_nonneg R)]


theorem resolvent_uniform (n m : ℕ) [NeZero n] (M : ℝ) (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : Mat n, ‖B‖ ≤ M → diskCap m ρ B →
      ∀ h ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, away B z h → ‖resolvent B z‖ ≤ C/h^m := by
  have hac : Continuous (fun A : Mat n => A.adjugate) := continuous_id.matrix_adjugate
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Mat n) (2*M+1)).exists_bound_of_continuousOn
    hac.continuousOn
  let C := max 1 (K/(min ρ 1)^n)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro B hB hc h hh z ha
  have hd := det_ne_of_away hh.1 ha
  have h0 := hh.1
  rcases le_total (M+1) ‖z‖ with hz|hz
  · apply le_trans (resolvent_far hB hz hd)
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ h0.le hh.2).trans hC
  · let T := z • (1 : Mat n) - B
    have ht : T ∈ Metric.closedBall (0 : Mat n) (2*M+1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, norm_one]
      linarith
    have hC0 := zero_le_one.trans hC
    rw [resolvent, Matrix.inv_def, Ring.inverse_eq_inv, norm_smul, norm_inv, ← div_eq_inv_mul,
      div_le_div_iff₀ (norm_pos_iff.mpr hd) (by positivity)]
    calc
      _ ≤ (C * (min ρ 1)^n) * h^m :=
        mul_le_mul_of_nonneg_right ((hK T ht).trans ((div_le_iff₀ (by positivity)).mp
          (show K/(min ρ 1)^n ≤ C from le_max_right _ _))) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (determinant_lower hr hc h0 hh.2 ha) hC0

theorem exclude_perturbed_root (hh : 0 < h) (ha : away B z h)
    (he : ‖resolvent B z‖ * ‖Y-B‖ < 1) : z ∉ roots Y := by
  have hd := isUnit_iff_ne_zero.mpr (det_ne_of_away hh ha)
  have hu := isUnit_one_sub_of_norm_lt_one ((norm_mul_le _ _).trans_lt he)
  have hunit := ((Matrix.isUnit_iff_isUnit_det _).mpr hd).mul hu
  rw [mul_sub, mul_one, ← Matrix.mul_assoc, resolvent, Matrix.mul_nonsing_inv _ hd,
    one_mul, sub_sub_sub_cancel_right] at hunit
  rw [mem_roots_iff, Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, not_not,
    Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hunit


theorem paired.mono {a b : ℝ} (hp : paired B Y a) (hle : a ≤ b) : paired B Y b := by
  obtain ⟨u,v,hu,hv,hw⟩ := hp
  exact ⟨u,v,hu,hv,fun i => (hw i).trans hle⟩

namespace Support

theorem resolventPairing (n m : ℕ) (M ρ : ℝ) (hm : m ∈ Icc 1 n) (hr : 0 < ρ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ nearZero fun h =>
      ∀ B : Mat n, ‖B‖ ≤ M → diskCap m ρ B →
        (∀ z : ℂ, away B z h → ‖resolvent B z‖ ≤ C / h^m) ∧
        ∀ Y : Mat n, ‖Y-B‖ ≤ c*h^m → paired B Y h := by
  have : NeZero n := ⟨by have := hm.1; have := hm.2; omega⟩
  obtain ⟨C,hC,hres⟩ := resolvent_uniform n m M hr
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let d := 1 / (2*((n*n : ℕ) : ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  let c := d^m / (2*C)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C,c,hC',hc,?_⟩
  unfold nearZero
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with h hh h1
  change 0 < h at hh
  change h < 1 at h1
  intro B hB hcap
  refine ⟨hres B hB hcap h ⟨hh,h1.le⟩,?_⟩
  intro Y hY
  let Q : Path n := fun t => B + t • (Y-B)
  have hq : Continuous Q := by unfold Q; fun_prop
  have hdh : d*h ∈ Ioc (0:ℝ) 1 := ⟨by positivity, (mul_le_of_le_one_left hh.le hd').trans h1.le⟩
  have hnear : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ roots (Q t), ∃ w ∈ roots B, ‖z-w‖ < d*h := by
    intro t ht z hz
    by_contra! he
    have hqt : ‖Q t - B‖ ≤ c*h^m := by
      rw [show Q t - B = t • (Y-B) by simp [Q], norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hY
    apply exclude_perturbed_root hdh.1 he _ hz
    calc
      _ ≤ C/(d*h)^m * (c*h^m) := mul_le_mul (hres B hB hcap _ hdh z he)
        hqt (norm_nonneg _) (by positivity)
      _ = 1/2 := by unfold c; rw [mul_pow]; field_simp
      _ < 1 := by norm_num
  apply (pair_along Q hq.continuousOn (by simp [Q]) (by simp [Q]) hdh.1 hnear).mono
  unfold d
  field_simp
  linarith

end Support
end Crossing
