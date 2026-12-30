module

public import Proofs.LocalUpper

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Exceptional
open Adapt Cluster Crossing.Partition Propagation Moving Real
variable {n m j i : ℕ} {s M L ρ ε d a b x y t u v δ C H K : ℝ}
  {A : Path n} {P : Mesh} {T : Finset (Mat n → ℂ)}

variable {Z U : Set ℝ} {w : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

theorem indicator_int (hi : IntervalIntegrable w volume a b) (ho : IsOpen U) :
    IntervalIntegrable (U.indicator w) volume a b :=
  ⟨hi.1.indicator ho.measurableSet,hi.2.indicator ho.measurableSet⟩

theorem null_neighborhood (hab : a ≤ b) (hz : volume Z = 0)
    (hi : IntervalIntegrable w volume a b) (hδ : 0 < δ) :
    ∃ U ⊇ Z, IsOpen U ∧ (∫ x in a..b, U.indicator w x) < δ := by
  have h := (hasFiniteIntegral_iff_norm w).mp hi.1.hasFiniteIntegral
  obtain ⟨r,hr,hh⟩ := exists_pos_setLIntegral_lt_of_measure_lt h.ne
    (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  obtain ⟨U,hU,ho,hu⟩ := Z.exists_isOpen_lt_of_lt r (hz.trans_lt hr)
  refine ⟨U,hU,ho,?_⟩
  rw [intervalIntegral.integral_of_le hab,integral_indicator ho.measurableSet]
  exact (le_abs_self _).trans_lt ((norm_integral_le_lintegral_norm w).trans_lt
    (ENNReal.toReal_lt_of_lt_ofReal (hh U ((Measure.restrict_le_self U).trans_lt hu))))

theorem uniform_null (hab : a ≤ b) (hz : volume Z = 0)
    (hi : ∀ d ∈ Ioc (0:ℝ) 1, IntervalIntegrable (f d) volume a b ∧
      (∫ x in a..b, f d x) ≤ C)
    (hm : ∀ d ∈ Ioc (0:ℝ) 1, ∀ d' ∈ Ioc (0:ℝ) d, ∀ z ∈ Icc a b, f d z ≤ f d' z)
    (hδ : 0 < δ) :
    ∃ U ⊇ Z, IsOpen U ∧ nearZero fun d => (∫ x in a..b, U.indicator (f d) x) ≤ δ := by
  let F := fun d => ∫ z in a..b, f d z
  let S := F '' Ioc (0:ℝ) 1
  have hS : S.Nonempty := ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩
  have hb : BddAbove S := by
    refine ⟨C,?_⟩
    rintro y ⟨u,hu,rfl⟩
    exact (hi u hu).2
  obtain ⟨_,⟨u,hu,rfl⟩,hl⟩ := exists_lt_of_lt_csSup hS
    (sub_lt_self (sSup S) (half_pos hδ))
  have hI := (hi u hu).1
  obtain ⟨U,hU,ho,hu'⟩ := null_neighborhood hab hz hI (half_pos hδ)
  refine ⟨U,hU,ho,?_⟩
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const hu.1] with d hd hd'
  have hd1 : d ∈ Ioc (0:ℝ) 1 := ⟨hd,hd'.le.trans hu.2⟩
  have hI' := (hi d hd1).1
  have h0 := indicator_int hI ho
  have h1 := indicator_int hI' ho
  have h2 : ∀ z ∈ Icc a b,
      U.indicator (f d) z - U.indicator (f u) z ≤ f d z - f u z := by
    intro z hz
    by_cases h : z ∈ U
    · simp [h]
    · simpa [h] using hm _ hu d ⟨hd,hd'.le⟩ z hz
  have h3 := intervalIntegral.integral_mono_on hab (h1.sub h0) (hI'.sub hI) h2
  rw [intervalIntegral.integral_sub h1 h0,intervalIntegral.integral_sub hI' hI] at h3
  have h4 : F d ≤ sSup S := le_csSup hb ⟨d,hd1,rfl⟩
  change sSup S - δ / 2 < F u at hl
  change _ ≤ F d - F u at h3
  linarith


theorem mass_mono (T : Finset (Mat n → ℂ)) (H : ℝ) (m : ℕ) (A : Path n)
    (a b : ℝ) {d' : ℝ} (hd : d' ∈ Ioc (0:ℝ) d) (x : ℝ) :
    mass T H m A a b d x ≤ mass T H m A a b d' x := by
  have := hd.1
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro c _
  unfold termSpeed Variation.speed
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (add_le_add_left hd.2 _)

theorem mass_localize (Q : Tests n m M ρ) (h : parameters n m s M L ρ) (hm : 1 < m)
    (hs : saturated m s) (ha : admissible m s M L ρ a b A) (hab : a < b)
    (hz : volume Z = 0) (hH : 1 ≤ H) (hδ : 0 < δ) :
    ∃ U ⊇ Z, IsOpen U ∧ nearZero fun ε =>
      let w := mass Q.T H m A a b (scale m s ε)
      IntervalIntegrable w volume a b ∧ (∫ x in a..b, U.indicator w x) ≤ δ := by
  obtain ⟨C,hC,h₁⟩ := total_bound Q.smooth hH hm
    (show s ∈ Ioc (1:ℝ) 2 from ⟨(consequences hm hs).1,h.2.2.2.1⟩) h.bounds.1 h.bounds.2.1
  have hi : ∀ d ∈ Ioc (0:ℝ) 1, IntervalIntegrable (mass Q.T H m A a b d) volume a b ∧
      (∫ x in a..b, mass Q.T H m A a b d x) ≤ C*2 := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := h₁ A a b d ha.2.2.1 hab ha.2.1 hd.1
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (factor_small hm hs hd) hC.le)⟩
  obtain ⟨U,hU,ho,he⟩ := uniform_null hab.le hz hi
    (fun _ _ _ hd _ _ => mass_mono _ _ _ _ _ _ hd _) hδ
  have ht : Tendsto (scale m s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_tends h.1 h.2.2.1,
      near_pos.mono fun _ hp => scale_pos _ _ hp⟩
  refine ⟨U,hU,ho,?_⟩
  unfold nearZero
  filter_upwards [ht.eventually he,near_pos,
    (scale_tends h.1 h.2.2.1).eventually_lt_const zero_lt_one] with ε hε he' hε'
  exact ⟨(hi _ ⟨scale_pos _ _ he',hε'.le⟩).1,hε⟩

end Exceptional
end Crossing
