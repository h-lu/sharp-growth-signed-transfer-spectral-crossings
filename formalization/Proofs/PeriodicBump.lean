module

public import Crossing.Examples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Pulses
open Examples intervalIntegral

theorem piece {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hf : ∀ x, x ≤ a ∨ b ≤ x → f x = 0) (k : ℕ) (hk : ContDiff ℝ k f) :
    ContDiff ℝ k (fun t : ℝ => f (Int.fract t)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let y := fun t : ℝ => t - (⌊x⌋ : ℝ)
  have hy : Continuous y := continuous_id.sub continuous_const
  have he (t : ℝ) : Int.fract t = Int.fract (y t) := (Int.fract_sub_intCast _ _).symm
  by_cases h : 0 < y x
  · have hd : ContDiff ℝ k y := contDiff_id.sub contDiff_const
    refine ((hk.comp hd).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hy.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds h (show y x < 1 from Int.fract_lt_one _))] with t ht
    change 0 < y t ∧ y t < 1 at ht
    simp only [Function.comp_apply, he t,Int.fract_eq_self.mpr ⟨ht.1.le,ht.2⟩]
  have hz : y x = 0 := le_antisymm (le_of_not_gt h) (Int.fract_nonneg x)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hy.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (show max (b-1) (-1) < y x by rw [hz]; exact max_lt (by linarith) (by norm_num))
      (show y x < min a 1 by rw [hz]; exact lt_min ha zero_lt_one))] with t ht
  change max (b-1) (-1) < y t ∧ y t < min a 1 at ht
  rw [he t]
  apply hf
  rcases le_or_gt 0 (y t) with ht' | ht'
  · rw [Int.fract_eq_self.mpr ⟨ht',lt_of_lt_of_le ht.2 (min_le_right _ _)⟩]
    exact Or.inl (ht.2.le.trans (min_le_left _ _))
  · obtain ⟨hl,hr⟩ := max_lt_iff.mp ht.1
    rw [← Int.fract_add_one,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    exact Or.inr (by linarith)

theorem bump {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧ Function.Periodic f 1 ∧
      (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, t ≤ 1/2 - δ ∨ 1/2 + δ ≤ t → f t = 0) ∧
      δ ≤ ∫ x in (0:ℝ)..1, f x := by
  let B : ContDiffBump ((1:ℝ)/2) := ⟨δ/2,δ,by positivity,by linarith⟩
  have hz : ∀ x : ℝ, x ≤ 1/2 - δ ∨ 1/2 + δ ≤ x → B x = 0 := by
    intro x hx
    apply B.zero_of_le_dist
    rw [Real.dist_eq]
    change δ ≤ _
    rcases hx with hx | hx
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  let f := fun t : ℝ => B (Int.fract t)
  have hc : ∀ k : ℕ, ContDiff ℝ k f := fun k =>
    piece (by linarith) (by linarith) hz k B.contDiff
  have he (x) (hx : x ∈ Icc (0:ℝ) 1) : f x = B x := by
    rcases hx.2.eq_or_lt with h|h
    · subst x
      simp [f,hz 0 (Or.inl (by linarith)),hz 1 (Or.inr (by linarith))]
    · exact congrArg B (Int.fract_eq_self.mpr ⟨hx.1,h⟩)
  refine ⟨f,hc,fun x => congrArg B (Int.fract_add_one x),fun t => ⟨B.nonneg,B.le_one⟩,
    fun t ht ht' => (he t ht).trans (hz t ht'),?_⟩
  have hl : (0:ℝ) ≤ 1/2 - δ/2 := by linarith
  have hr : 1/2 + δ/2 ≤ (1:ℝ) := by linarith
  have hm : 1/2 - δ/2 ≤ 1/2 + δ/2 := by linarith
  refine le_trans ?_ (integral_mono_interval hl hm hr
    (Eventually.of_forall fun _ => B.nonneg) ((hc 0).continuous.intervalIntegrable _ _))
  have hh : EqOn f (fun _ => (1:ℝ)) (uIcc (1/2 - δ/2) (1/2 + δ/2)) := by
    rw [uIcc_of_le hm]
    intro x hx
    rw [he x ⟨hl.trans hx.1,hx.2.trans hr⟩]
    apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(δ/2) ≤ _ ∧ _ ≤ δ/2
    constructor <;> linarith [hx.1,hx.2]
  rw [integral_congr hh,intervalIntegral.integral_const,smul_eq_mul]
  linarith


theorem average_bound {δ q : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) (hq : 0 < q)
    {u : ℝ → ℝ} (hc : Continuous u) (hu : ∀ t, u t ∈ Icc (0:ℝ) δ⁻¹)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, t ≤ 1/2 - δ ∨ 1/2 + δ ≤ t → u t = 0) :
    (∫ t in (0:ℝ)..1, (u t)^q) ≤ 2 * δ^(1-q) := by
  let a := 1/2 - δ
  let b := 1/2 + δ
  have ha : 0 ≤ a := by unfold a;linarith
  have hb : b ≤ 1 := by unfold b;linarith
  have hab : a ≤ b := by unfold a b;linarith
  let w := fun t => (u t)^q
  have hi (x y : ℝ) : IntervalIntegrable w volume x y :=
    (hc.rpow_const (fun _ => Or.inr hq.le)).intervalIntegrable _ _
  have hl : EqOn w (fun _ => (0:ℝ)) (uIcc 0 a) := by
    rw [uIcc_of_le ha]
    intro t ht
    unfold w
    rw [hz t ⟨ht.1, ht.2.trans (hab.trans hb)⟩ (Or.inl ht.2),Real.zero_rpow hq.ne']
  have hr : EqOn w (fun _ => (0:ℝ)) (uIcc b 1) := by
    rw [uIcc_of_le hb]
    intro t ht
    unfold w
    rw [hz t ⟨(ha.trans hab).trans ht.1,ht.2⟩ (Or.inr ht.1),Real.zero_rpow hq.ne']
  change (∫ t in (0:ℝ)..1, w t) ≤ _
  rw [← integral_add_adjacent_intervals (hi 0 a) (hi a 1),
    ← integral_add_adjacent_intervals (hi a b) (hi b 1),
    integral_congr hl,integral_congr hr]
  simp only [intervalIntegral.integral_zero, zero_add, add_zero]
  refine le_trans (integral_mono_on hab (hi a b) (g := fun _ => δ⁻¹ ^ q)
    intervalIntegrable_const (fun t _ => Real.rpow_le_rpow (hu t).1 (hu t).2 hq.le)) ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,Real.inv_rpow hd.le,Real.rpow_sub hd,
    Real.rpow_one]
  unfold a b
  exact le_of_eq (by ring)

theorem exists_pulse (r : ℕ) (hr : 2 ≤ r) : ∃ u, pulse r u := by
  let q := 1 / (r:ℝ)
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hq : 0 < q := by unfold q;positivity
  have hq' : 0 < 1-q := by unfold q; rw [sub_pos,div_lt_iff₀ (by linarith)];linarith
  have hf : 0 < Real.log (1+1/(r.factorial:ℝ)) := Real.log_pos (by
    have := Nat.factorial_pos r
    exact lt_add_of_pos_right _ (by positivity))
  have he : Tendsto (fun δ : ℝ => ((r:ℝ)-1)^2 * (2 * δ^(1-q))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => ((r:ℝ)-1)^2 * (2 * δ^(1-q))) :=
      continuous_const.mul (continuous_const.mul
        (continuous_id.rpow_const (fun _ => Or.inr hq'.le)))
    simpa [Real.zero_rpow hq'.ne'] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨δ,hd,hd',hsmall⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
      (he.eventually (gt_mem_nhds hf)))).exists
  obtain ⟨f,hk,hp,hu,hz,hi⟩ := bump hd hd'
  let m := ∫ t in (0:ℝ)..1, f t
  have hm : 0 < m := lt_of_lt_of_le hd hi
  let u := fun t => f t / m
  have h0 (t) : u t ∈ Icc (0:ℝ) δ⁻¹ := by
    refine ⟨div_nonneg (hu t).1 hm.le,?_⟩
    rw [← one_div]
    exact div_le_div₀ zero_le_one (hu t).2 hd hi
  have h1 (t) (ht : t ∈ Icc (0:ℝ) 1) (hh : t ≤ 1/2 - δ ∨ 1/2 + δ ≤ t) : u t = 0 := by
    simp [u,hz t ht hh]
  have hd0 : 0 < δ := hd
  refine ⟨u, fun k => (hk k).div_const _,fun t => congrArg (· / m) (hp t),
    fun t => (h0 t).1, ⟨1/2-δ,1/2+δ,by linarith,by linarith,by linarith,?_⟩,?_,?_⟩
  · intro t ht hn
    exact ⟨le_of_not_gt fun h => hn (h1 t ht (Or.inl h.le)),
      le_of_not_gt fun h => hn (h1 t ht (Or.inr h.le))⟩
  · unfold u
    rw [intervalIntegral.integral_div]
    exact div_self hm.ne'
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (average_bound hd hd' hq ((hk 0).continuous.div_const _) h0 h1) (sq_nonneg _)) hsmall

end Pulses
end Crossing
