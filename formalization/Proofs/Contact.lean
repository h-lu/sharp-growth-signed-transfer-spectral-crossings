module

public import Proofs.Hit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem finiteError_of_bounds {x : EReal} {y h : ℝ}
    (hl : ((y-h : ℝ) : EReal) ≤ x) (hu : x ≤ ((y+h : ℝ) : EReal)) : finiteError x y h := by
  have he := EReal.coe_toReal (hu.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hl).ne'
  refine ⟨x.toReal, he.symm, ?_⟩
  rw [← he, EReal.coe_le_coe_iff] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Both outer thresholds, and every intermediate threshold, obey the same
bound. Attainment of the infimum of the approximate level set is not needed. -/
theorem contactOrder.enclosure {f g : ℝ → ℝ} {a b xe r ν μ h q : ℝ}
    (hc : contactOrder f a b xe r ν μ) (hx : xe ∈ Icc a b) (hz : f xe = 0)
    (hg : approx a b h f g) (hh : 2*h < μ*r^ν) (hq : q ∈ Icc (-h) h) :
    finiteError (hitLevel a b g q) xe ((2*h/μ)^(1/ν)) := by
  obtain ⟨hμ, hr, hν, hxr, hpre, hpost⟩ := hc
  have h0 := (abs_nonneg _).trans (hg xe hx)
  let d := (2*h/μ)^(1/ν)
  have hd : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hpow : μ*d^ν = 2*h := by
    unfold d
    rw [one_div, Real.rpow_inv_rpow (by positivity) hν.ne', mul_div_cancel₀ _ hμ.ne']
  have hdr : d < r := by
    apply (Real.rpow_lt_rpow_iff hd hr.le hν).mp
    exact (mul_lt_mul_iff_right₀ hμ).mp (hpow.trans_lt hh)
  refine finiteError_of_bounds (le_hitLevel ?_) ?_
  · intro y hy hgy
    apply EReal.coe_le_coe_iff.mpr
    by_contra! h
    have h1 := hpre y ⟨hy.1,by change y < xe - d at h; linarith⟩
    have h2 := (abs_le.mp (hg y hy)).2
    have h3 : d < min r (xe-y) := lt_min hdr (by change y < xe - d at h; linarith)
    have h4 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hd h3 hν) hμ
    linarith [hq.1]
  · have hy : xe+d ∈ Icc a b := ⟨hx.1.trans (le_add_of_nonneg_right hd), by linarith⟩
    have hf : 2*h ≤ f (xe+d) := by
      rcases hd.eq_or_lt with h|h
      · rw [← h, add_zero, hz]
        rw [← h, Real.zero_rpow hν.ne', mul_zero] at hpow
        exact hpow.ge
      · exact hpow.ge.trans (hpost d ⟨h, hdr.le⟩)
    exact hitLevel_le hy (by linarith [(abs_le.mp (hg _ hy)).1, hq.2])

theorem higherContact {n : ℕ} (A : Path n) (ε a a₀ b xe r ν μ h : ℝ)
    (v : Vec n) (g : ℝ → ℝ) (he : 0 < ε) (hA : IntegrableOn A (Icc a b))
    (hv : entry A ε a a₀ b v) (hx : firstReturn A ε a b v xe)
    (hc : contactOrder (level A ε a v) a₀ b xe r ν μ)
    (hg : approx a₀ b h (level A ε a v) g) (hh : 2*h < μ*r^ν) :
    let d := (2*h/μ)^(1/ν)
    finiteError (hitLevel a₀ b g (-h)) xe d ∧ finiteError (hitLevel a₀ b g h) xe d := by
  have hx' := (firstReturn_iff (hv.1.le.trans hv.2.1) he hA hv.nonzero).mp hx
  have hxe : xe ∈ Icc a₀ b := ⟨(hv.after hx).le,hx.1.2⟩
  have h0 := (abs_nonneg _).trans (hg xe hxe)
  exact ⟨hc.enclosure hxe hx'.2.1 hg hh (left_mem_Icc.mpr (by linarith)),
    hc.enclosure hxe hx'.2.1 hg hh (right_mem_Icc.mpr (by linarith))⟩

end Crossing

