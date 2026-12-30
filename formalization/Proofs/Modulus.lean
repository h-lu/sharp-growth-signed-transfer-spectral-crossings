module

public import Crossing.Limits
public import Proofs.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Propagation Adapt

theorem modulusGrowth (n m : ℕ) (M L ρ : ℝ) (hm : m ∈ Icc 2 n) (hr : 0 < ρ) :
    ∃ C c c₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ω d : ℝ → ℝ, MonotoneOn ω (Ici 0) → ω 0 = 0 →
      Tendsto ω (𝓝[>] 0) (𝓝 0) → Tendsto d (𝓝[>] 0) (𝓝 0) →
      (nearZero fun ε => ε ≤ d ε ∧ ω (ε/d ε) ≤ c*(d ε)^m) →
      nearZero fun ε => ∀ (a b : ℝ) (A : Path n), modulusClass m M L ρ a b ω A →
        (∃ P : Mesh, P.onInterval a b ∧ P.budget m L C (d ε) ε ∧
          diskBounds P A m ε a b C c₀ (d ε)) ∧
        (ε*Real.log (1/ε) ≤ d ε → upper A ε a b C (d ε)) := by
  have hm1 : 1 < m := hm.1
  have : NeZero n := ⟨(zero_lt_one.trans (hm1.trans_le hm.2)).ne'⟩
  obtain ⟨W⟩ := bounds_exist n m M hr hm1.le
  let D := L/1+1
  let K := expense n (Fixed.cost W D) L
  have hk : 1 ≤ K := (Fixed.cost_spec W D).1.trans (expense_ge n _ _)
  let C := max D (finalCost n m K)
  have hK : K ≤ C := (finalCost_ge n m (zero_le_one.trans hk)).trans (le_max_right _ _)
  have hC := zero_lt_one.trans_le (hk.trans hK)
  refine ⟨C,W.radius,1,hC,W.radius_pos,zero_lt_one,?_⟩
  intro ω d hω _ _ hd hs
  have hsmall := small_scale hd (show nearZero fun ε => ε ≤ d ε from
    Filter.Eventually.mono hs (fun _ h => h.1))
  unfold nearZero
  filter_upwards [hsmall,hs] with ε ht h
  obtain ⟨he,hde,hrd⟩ := ht
  have hd' := he.trans_le hde
  intro a b A ha
  obtain ⟨hab,hl,hA,hg⟩ := ha
  let P := Mesh.grid a b (ε/d ε)
  have hp : P.onInterval a b ∧ P.fine (ε/d ε) :=
    ⟨(Mesh.grid_spec hab (div_pos he hd')).1,(Mesh.grid_spec hab (div_pos he hd')).2.1⟩
  have hc : (P.cells:ℝ) ≤ D*d ε/ε := by
    simpa only [one_mul] using Mesh.count_grid hab hl zero_lt_one he hde
  have hs' : size P A (W.radius*(d ε)^m) := by
    intro i hi u hu
    have h₁ := (hg u (hp.1.cell_sub hi hu)).2.2 _ (hp.1.cut_mem hi.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at h₁
    exact h₁.trans ((hω (sub_nonneg.mpr hu.1) (div_pos he hd').le
      ((sub_le_sub hu.2 (le_refl (P.cut i))).trans (hp.2 i hi))).trans h.2)
  have hest : estimate P A m a b ε (d ε) K := Fixed.uniform W hp.1 hl hA
    (fun y hy => ⟨(hg y hy).1,(hg y hy).2.1⟩) hs' he hd' hc
  refine ⟨⟨P,hp.1,?_,(hest.mono he hd' (zero_le_one.trans hk) hK).disk hp.1 hA he⟩,?_⟩
  · rw [Mesh.budget, ite_eq_right hm1.ne']
    exact hc.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hd'.le) he.le)
  · intro hlog
    exact (hest.upper_perturbed hp.1 hA (zero_lt_one.trans_le hk) he hde hrd (Or.inr hlog)).1.mono
      hd'.le (le_max_right _ _)

end Crossing
