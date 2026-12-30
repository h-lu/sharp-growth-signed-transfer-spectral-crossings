module

public import Proofs.Slopes
public import Proofs.Hit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section Scalar
variable {a b p κ z h x : ℝ} {f : ℝ → ℝ}

/-- A scalar first return after a strictly negative entry segment. -/
theorem zero_outward (hap : a < p) (hpb : p ≤ b)
    (hf : ContinuousOn f (Icc p b)) (hin : ∀ y ∈ Ioc a p, f y < 0)
    (hm : StrictMonoOn f (Icc p b)) :
    ((∃ x, firstZero a b f x) ↔ 0 ≤ f b) ∧
    (0 ≤ f b → ∃! x, x ∈ Ioc a b ∧ f x = 0) := by
  have hb := right_mem_Icc.mpr hpb
  have hafter : ∀ x ∈ Ioc a b, f x = 0 → x ∈ Icc p b := by
    intro y hy he
    exact ⟨le_of_not_gt fun h => (hin y ⟨hy.1,h.le⟩).ne he, hy.2⟩
  have hex : 0 ≤ f b → ∃ x, x ∈ Icc p b ∧ f x = 0 := fun h =>
    intermediate_value_Icc hpb hf (show (0 : ℝ) ∈ Icc (f p) (f b) from
      ⟨(hin p ⟨hap, le_rfl⟩).le, h⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨y,hy,he,-⟩
    exact he.ge.trans (hm.monotoneOn (hafter _ hy he) hb hy.2)
  · intro h
    obtain ⟨y,hy,he⟩ := hex h
    refine ⟨y, ⟨hap.trans_le hy.1, hy.2⟩, he, ?_⟩
    intro w hw
    rcases le_total w p with h|h
    · exact hin w ⟨hw.1,h⟩
    · exact (hm ⟨h,hw.2.le.trans hy.2⟩ hy hw.2).trans_eq he
  · intro h
    obtain ⟨y,hy,he⟩ := hex h
    exact ⟨y, ⟨⟨hap.trans_le hy.1,hy.2⟩,he⟩, fun w hw =>
      hm.injOn (hafter w hw.1 hw.2) hy (hw.2.trans he.symm)⟩

theorem slope_location
    (hs : ∀ x ∈ Icc p b, ∀ y ∈ Icc p b, x ≤ y → κ*(y-x) ≤ f y - f x)
    (hk : 0 < κ) (hz : z ∈ Icc p b) (hh : |f z| ≤ h)
    (hx : x ∈ Icc p b) (he : f x = 0) : |x-z| ≤ h/κ := by
  rw [le_div_iff₀ hk]
  rcases le_total z x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(abs_le.mp hh).1, hs z hz x hx h]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [(abs_le.mp hh).2, hs x hx z hz h]

theorem clockData.bound {k : ℝ → ℝ} {ε K : ℝ} (hk : clockData k a b K) (he : 0 < ε)
    (hz : z ∈ Icc a b) (hx : x ∈ Icc a b) :
    |clock k ε a x - clock k ε a z| ≤ K * |x-z| / ε := by
  have hab := hz.1.trans hz.2
  have hki := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk.1
  have sub : uIcc z x ⊆ Icc a b := by
    rw [← uIcc_of_le hab] at hz hx ⊢
    exact uIcc_subset_uIcc hz hx
  have hint : ∀ y ∈ Icc a b, IntervalIntegrable k volume a y := by
    intro y hy
    rw [← uIcc_of_le hab] at hy
    exact hki.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)
  rw [clock, clock, ← sub_div, intervalIntegral.integral_interval_sub_left (hint x hx) (hint z hz),
    abs_div, abs_of_pos he, div_le_div_iff_of_pos_right he, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  obtain ⟨hpos,hK⟩ := hk.2 u (sub (uIoc_subset_uIcc hu))
  rwa [Real.norm_eq_abs, abs_of_pos hpos]

end Scalar


theorem transverseHit {n : ℕ} (A : Path n) (ε a a₀ p b M κ K : ℝ)
    (v : Vec n) (k : ℝ → ℝ) (he : 0 < ε) (hA : IntegrableOn A (Icc a b))
    (hM : ∀ x ∈ Icc p b, ‖A x‖ ≤ M) (hk : clockData k a b K)
    (hout : outward A ε a a₀ p b κ v) :
    let f := level A ε a v
    ((∃ xe, firstReturn A ε a b v xe) ↔ 0 ≤ f b) ∧
    (0 ≤ f b → ∃! x, x ∈ Ioc a b ∧ f x = 0) ∧
    ∀ z ∈ Icc p b, ∀ h : ℝ, |f z| ≤ h →
      (interiorTest p b κ z h → ∃ xe, firstReturn A ε a b v xe) ∧
      ∀ xe, firstReturn A ε a b v xe → clockEstimate A ε a M κ K z xe h v k := by
  obtain ⟨hv,hp,hκ,hpre,hrad⟩ := hout
  have hap := hv.1.trans_le hp.1
  have hab := hap.le.trans hp.2
  have ha := left_mem_Icc.mpr hab
  have hpb := hp.2
  let f := level A ε a v
  have hsub : Icc p b ⊆ Icc a b := Icc_subset_Icc_left hap.le
  have hc : ContinuousOn f (Icc p b) := (level_cont hab hA ha hv.nonzero ε).mono hsub
  have hin : ∀ y ∈ Ioc a p, f y < 0 := by
    intro y hy
    rcases le_total y a₀ with h|h
    · exact hv.level_neg he hA _ ⟨hy.1,h⟩
    · exact hpre _ ⟨h,hy.2⟩
  have hs : ∀ x ∈ Icc p b, ∀ y ∈ Icc p b, x ≤ y → κ*(y-x) ≤ f y - f x :=
    fun _ hx _ hy => level_slope hap.le hpb hA ha hv.nonzero he hrad hx hy
  have hmono : StrictMonoOn f (Icc p b) := fun x hx y hy h =>
    sub_pos.mp ((mul_pos hκ (sub_pos.mpr h)).trans_le (hs x hx y hy h.le))
  have hzero := zero_outward hap hpb hc hin hmono
  have hret : (∃ xe, firstReturn A ε a b v xe) ↔ 0 ≤ f b :=
    (exists_congr fun _ => firstReturn_iff hab he hA hv.nonzero).trans hzero.1
  refine ⟨hret,hzero.2,?_⟩
  intro z hz h hh
  change |f z| ≤ h at hh
  constructor
  · intro test
    apply hret.mpr
    have h1 : h/κ ≤ b-z := by linarith [test.2]
    have h2 := (div_le_iff₀ hκ).mp h1
    linarith [hs z hz b (right_mem_Icc.mpr hpb) hz.2, (abs_le.mp hh).1]
  · intro xe hxe
    have heq : f xe = 0 := ((firstReturn_iff hab he hA hv.nonzero).mp hxe).2.1
    have hxp : xe ∈ Icc p b :=
      ⟨le_of_not_gt fun h => (hin xe ⟨hxe.1.1,h.le⟩).ne heq, hxe.1.2⟩
    have htime := slope_location hs hκ hz hh hxp heq
    have hK := (hk.2 _ ha).1.trans_le (hk.2 _ ha).2
    have hM0 := (norm_nonneg _).trans (hM _ hz)
    refine ⟨htime, (hk.bound he (hsub hz) (hsub hxp)).trans ?_,
      (direction_bound hap.le hpb hA ha hv.nonzero he hM hz hxp).trans ?_⟩
    · calc
        K * |xe-z| / ε ≤ K * (h/κ) / ε := by gcongr
        _ = _ := by ring
    · calc
        2*M/ε * |xe-z| ≤ 2*M/ε * (h/κ) := by gcongr
        _ = _ := by ring

end Crossing

