module

public import Proofs.Transverse
public import Proofs.Twist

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

theorem act_neg (X : Mat n) (v : Vec n) : act (-X) v = -act X v := by
  simp [act]

theorem rayleigh_neg (X : Mat n) (v : Vec n) : rayleigh (-X) v = -rayleigh X v := by
  rw [rayleigh,rayleigh,act_neg,inner_neg_right,neg_div]

theorem contract_on (ha : a ≤ x) (hb : x ≤ b) (he : 0 < ε)
    (hA : IntegrableOn A (Icc a b)) (hv : v ≠ 0)
    (h : ∀ t ∈ Icc a x, radial (-A t) c)
    (ht : t ∈ Icc a x) (hy : y ∈ Icc t x) :
    level A ε a v y + c*(y-t) ≤ level A ε a v t := by
  have hab := ha.trans hb
  have hi := left_mem_Icc.mpr hab
  have hs : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le ha,uIcc_of_le hab]
    exact Icc_subset_Icc_right hb
  have hx : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hb
  have hd : ∀ᵐ u ∂volume.restrict (Icc a x), c ≤ deriv (-level A ε a v) u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hx (level_deriv hab hA hi hv he),
      ae_restrict_mem measurableSet_Icc] with u hu hu'
    rw [hu.neg.deriv,← rayleigh_neg]
    exact (h u hu').le (act_U_ne hab hA hi (hx hu') hv ε)
  have h₁ := ac_slope_lower ((level_ac hab hA hi hv ε).mono hs).neg hd ht
    (show y ∈ Icc a x from ⟨ht.1.trans hy.1,hy.2⟩) hy.1
  simp only [Pi.neg_apply] at h₁
  linarith

theorem initial_level (hv : ‖v‖ = 1) (A : Path n) (a ε : ℝ) : level A ε a v a = 0 := by
  simp [level,radius,U_aa,hv]

namespace Support

theorem contractingEntry {n : ℕ} (A : Path n) (ε a a₀ b κ : ℝ) (v : Vec n)
    (he : 0 < ε) (hk : 0 < κ) (ha : a < a₀) (hb : a₀ ≤ b)
    (hv : ‖v‖ = 1) (hA : IntegrableOn A (Icc a b))
    (h : ∀ x ∈ Icc a a₀, radial (-A x) κ) : entry A ε a a₀ b v := by
  refine ⟨ha,hb,hv,?_⟩
  intro x hx
  have hne := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv];norm_num)
  have hab := ha.le.trans hb
  apply (level_neg he (radius_pos hab hA (left_mem_Icc.mpr hab)
    ⟨hx.1.le,hx.2.trans hb⟩ hne ε)).mp
  have ht := contract_on ha.le hb he hA hne h (left_mem_Icc.mpr ha.le) (Ioc_subset_Icc_self hx)
  rw [initial_level hv] at ht
  exact (lt_add_of_pos_right _ (mul_pos hk (sub_pos.mpr hx.1))).trans_le ht

end Support
end Crossing
