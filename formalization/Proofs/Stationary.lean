module

public import Proofs.Weight

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Variation
open Real
variable {k : ℕ} {s M L a b d r x y z u v C D : ℝ}
  {f g w : ℝ → ℝ}

/-- One monotone interval estimate suffices, even for infinitely many stationary points. -/
theorem stationary_bound (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (h0 : ∀ u ∈ Icc a b, g u = 0 → w u = 0)
    (hc : 0 < C) (hd : 0 ≤ D)
    (piece : ∀ u v, a ≤ u → u < v → v ≤ b → (∀ z ∈ Ioo u v, g z ≠ 0) →
      (∫ x in u..v, w x) ≤ D ∧ (g u = 0 → (∫ x in u..v, w x) ≤ C * (v-u))) :
    (∫ x in a..b, w x) ≤ D + (C+1)*(b-a) := by
  have hi : IntervalIntegrable w volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw.integrableOn_Icc
  let V := fun t => (∫ z in a..t, w z) - (C+1)*(t-a)
  have hv : ContinuousOn V (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hab] at h
    exact h.sub (continuousOn_const.mul (continuous_id'.continuousOn.sub continuousOn_const))
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hv
  have hxb : V b ≤ V x := hmax (right_mem_Icc.mpr hab)
  suffices h : V x ≤ D by
    exact sub_le_iff_le_add.mp (hxb.trans h)
  rcases hx.1.eq_or_lt with he|he
  · subst x
    simpa [V] using hd
  have ht : ∀ y ∈ Ico a x, C*(x-y) < ∫ z in y..x, w z := by
    intro y hy
    have hy' : y ∈ Icc a b := ⟨hy.1,hy.2.le.trans hx.2⟩
    have ha := left_mem_Icc.mpr hab
    have h1 : V y ≤ V x := hmax hy'
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (interval_sub hi ha hy') (interval_sub hi hy' hx)
    unfold V at h1
    linarith [hy.2]
  have hgx : g x ≠ 0 := by
    intro hz
    have hx0 := h0 x hx hz
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hw x hx) (gt_mem_nhds (show w x < C by rwa [hx0])))
    obtain ⟨y,hy,hyx⟩ := exists_between (max_lt he (sub_lt_self x hδ))
    have hym := (max_lt_iff.mp hy).1
    have hb : ∀ z ∈ Icc y x, w z ≤ C := by
      intro z hz
      apply le_of_lt
      apply hh
      refine ⟨?_,hym.le.trans hz.1,hz.2.trans hx.2⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz.2)]
      linarith [(max_lt_iff.mp hy).2,hz.1]
    have h2 := intervalIntegral.integral_mono_on hyx.le
      (interval_sub hi ⟨hym.le,hyx.le.trans hx.2⟩ hx) intervalIntegrable_const hb
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h2
    exact (ht y ⟨hym.le,hyx⟩).not_ge h2
  let Z := Icc a x ∩ g ⁻¹' {0}
  by_cases hz : Z.Nonempty
  · have hgz := hg.mono (Icc_subset_Icc_right hx.2)
    have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
      (hgz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨y,⟨hy,hy0⟩,hlast⟩ := hZ.exists_isGreatest hz
    have hy0' : g y = 0 := hy0
    have hyx := hy.2.lt_of_ne (by rintro rfl; contradiction)
    have hn : ∀ z ∈ Ioo y x, g z ≠ 0 := by
      intro z hz hze
      exact hz.1.not_ge (hlast ⟨⟨hy.1.trans hz.1.le,hz.2.le⟩,hze⟩)
    exact False.elim ((ht y ⟨hy.1,hyx⟩).not_ge ((piece y x hy.1 hyx hx.2 hn).2 hy0'))
  · have hn : ∀ z ∈ Ioo a x, g z ≠ 0 := fun z hz' hze =>
      hz ⟨z,⟨hz'.1.le,hz'.2.le⟩,hze⟩
    exact (sub_le_self _ (mul_nonneg (by positivity : 0 ≤ C+1)
      (sub_nonneg.mpr he.le))).trans (piece a x le_rfl he hx.2 hn).1


theorem one_sign (hc : ContinuousOn g (Icc a b)) (hn : ∀ z ∈ Ioo a b, g z ≠ 0) :
    (∀ z ∈ Ioo a b, 0 ≤ g z) ∨ (∀ z ∈ Ioo a b, g z ≤ 0) := by
  by_contra! h
  obtain ⟨⟨u,hu,hgu⟩,⟨v,hv,hgv⟩⟩ := h
  obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value hu hv
    (hc.mono Ioo_subset_Icc_self) (show (0:ℝ) ∈ Icc (g u) (g v) from ⟨hgu.le,hgv.le⟩)
  exact hn z hz he

def density (k : ℕ) (d : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := weight k d (f x) * |g x|

theorem density_cont (k : ℕ) (hd : 0 < d) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (density k d f g) (Icc a b) :=
  ((weight_cont k hd).comp_continuousOn hf).mul hg.abs

theorem weighted_piece (hk : 0 < k) (hs : 1 < s) (hd : 0 < d) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z) (hn : ∀ z ∈ Ioo a b, g z ≠ 0) :
    (∫ z in a..b, density k d f g z) ≤ 2 * factor k s d * area s |f b-f a| := by
  have hu := uIcc_of_le hab
  rw [← hu] at hf hg
  have he := intervalIntegral.integral_comp_mul_deriv''
    (g := weight k d) hf (f' := g) (by
      rw [min_eq_left hab,max_eq_right hab]
      exact fun z hz => (hfg z hz).hasDerivWithinAt) hg (weight_cont k hd).continuousOn
  apply le_trans _ (weight_abs hk hs hd (f a) (f b))
  rw [← he]
  have hi := (((weight_cont k hd).comp_continuousOn hf).mul hg).intervalIntegrable (μ := volume)
  have hw := (((weight_cont k hd).comp_continuousOn hf).mul hg.abs).intervalIntegrable (μ := volume)
  rw [hu] at hg
  rcases one_sign hg hn with h|h
  · apply le_trans _ (le_abs_self _)
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab hw hi
    intro z hz
    simp only [Pi.mul_apply,Function.comp_apply,abs_of_nonneg (h z hz),le_refl]
  · apply le_trans _ (neg_le_abs _)
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab hw hi.neg
    intro z hz
    simp only [Pi.mul_apply,Function.comp_apply,Pi.neg_apply,abs_of_nonpos (h z hz),mul_neg,le_refl]

end Variation
end Crossing
