module

public import Proofs.PassageRadial

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Passage

/-- Keep the contraction accumulated on a fixed negative interval. It covers
the entire short central interval even with just the uniform norm bound there. -/
theorem uniform_entry (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hs : 0 < σ) (hg : 0 < g) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ x₀ ∈ Ioo 0 r, ∃ κ > (0:ℝ), ∀ᶠ l in atTop,
      ∀ P : Passage n k, P.bounded M g → P.σ = σ →
        (∀ x ∈ Icc (-1) (-x₀), radial (-P.A (1/l) x) κ) ∧
        (∀ x ∈ Icc (-1) b, ‖P.A (1/l) x‖ ≤ b*|M|+1) ∧
        ∀ v : Vec n, ‖v‖ = 1 → outward (P.A (1/l)) (1/l) (-1) (-x₀) x₀ b κ v ∧
          level (P.A (1/l)) (1/l) (-1) v x₀ ≤ -g/16 := by
  let L := b*|M|+1
  have hb' : 0 < b := by linarith
  have hL : 0 < L := by unfold L;positivity
  let r := min (1/2) (g/(32*L))
  refine ⟨r,⟨by unfold r;positivity,(min_le_left ..).trans_lt (by norm_num)⟩,?_⟩
  intro x₀ hx
  have hx' := hx.1
  have hx₁ := hx.2.trans_le (min_le_left ..)
  have hx₂ := (lt_div_iff₀ (by positivity : 0 < 32*L)).mp (hx.2.trans_le (min_le_right ..))
  have hk : 0 < x₀*g/2 := by positivity
  refine ⟨x₀*g/2,hk,?_⟩
  filter_upwards [pert_small n k M g hs hk,pert_small n k M g hs zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with l hm hu hl P hp hσ
  have hε : 0 < 1/l := by positivity
  have hcap := hp.field_cap hb (hu P hp hσ)
  have hrad := hp.radial_estimates hx' (hm P hp hσ)
  have hneg (t) (ht : t ∈ Icc (-1) (-x₀)) := hrad.1 t ht.2
  refine ⟨hneg,hcap,?_⟩
  intro v hv
  have hne := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv];norm_num)
  have hA := (P.cont_A (1/l)).integrableOn_Icc (a := -1) (b := b) (μ := volume)
  have ha : (-1:ℝ) < -x₀ := by linarith
  have hc : -x₀ ≤ b := by linarith
  have he := Support.contractingEntry _ _ _ _ _ _ _ hε hk ha hc hv hA hneg
  have hin (t) (ht : t ∈ Icc (-1:ℝ) (-(1/2))) :
      radial (-P.A (1/l) t) (1/2*g/2) :=
    (hp.radial_estimates (by norm_num : (0:ℝ) < 1/2)
      (fun u => (hm _ hp hσ u).trans (by nlinarith))).1 t ht.2
  have h₁ := contract_on (by norm_num : (-1:ℝ) ≤ -(1/2)) (by linarith : -(1/2:ℝ) ≤ b)
    hε hA hne hin (by norm_num : (-1:ℝ) ∈ Icc (-1) (-(1/2))) (right_mem_Icc.mpr (by norm_num))
  rw [initial_level hv] at h₁
  have h₂ := contract_on ha.le hc hε hA hne hneg
    (show -(1/2:ℝ) ∈ Icc (-1) (-x₀) from ⟨by norm_num,by linarith⟩)
    (right_mem_Icc.mpr (by linarith))
  have hw (t) (ht : t ∈ Icc (-x₀) x₀) :
      level (P.A (1/l)) (1/l) (-1) v t ≤ -g/16 := by
    have h₃ := level_bound (by linarith : (-1:ℝ) ≤ b) hA (left_mem_Icc.mpr (by linarith))
      hne hε hcap ⟨ha.le,hc⟩ (show t ∈ Icc (-1) b from ⟨ha.le.trans ht.1,by linarith [ht.2]⟩)
    have h₄ := (le_abs_self _).trans h₃
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h₄
    change _ ≤ L*(t - -x₀) at h₄
    linarith [mul_nonneg hk.le (show 0 ≤ -x₀ - -(1/2) by linarith),
      mul_le_mul_of_nonneg_left ht.2 hL.le]
  exact ⟨⟨he,⟨by linarith,by linarith⟩,hk,fun t ht => (hw t ht).trans_lt (by linarith),
    fun t ht => hrad.2 t ht.1⟩,hw _ (right_mem_Icc.mpr (by linarith))⟩

end Passage

namespace Support

theorem passageEntry (n k : ℕ) (M g b σ : ℝ) (hb : 1 < b) (hs : 0 < σ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Ioo 0 r, ∃ κ > (0 : ℝ), ∀ᶠ l in atTop,
      ∀ P : Passage n k, P.bounded M g → P.σ = σ →
        (∀ x ∈ Icc (-1) (-x₀), radial (-P.A (1/l) x) κ) ∧
        ∀ v : Vec n, ‖v‖ = 1 → outward (P.A (1/l)) (1/l) (-1) (-x₀) x₀ b κ v := by
  by_cases hg : 0 < g
  · obtain ⟨r,hr,h⟩ := Passage.uniform_entry n k M g hb hs hg
    refine ⟨r,hr,?_⟩
    intro x₀ hx
    obtain ⟨κ,hκ,hh⟩ := h x₀ hx
    refine ⟨κ,hκ,?_⟩
    filter_upwards [hh] with l hl P hp hσ
    exact ⟨(hl P hp hσ).1,fun v hv => ((hl P hp hσ).2.2 v hv).1⟩
  exact ⟨1/2,by norm_num,fun _ _ => ⟨1,one_pos,
    Eventually.of_forall fun _ _ hp => False.elim (hg hp.gap_pos)⟩⟩

end Support
end Crossing
