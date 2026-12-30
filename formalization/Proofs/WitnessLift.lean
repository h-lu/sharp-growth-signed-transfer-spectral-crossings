module

public import Proofs.ImaginaryFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}

/-- Add zero rates, preserving the lower bound in every proper exterior degree. -/
theorem embedding (hn : 2 ≤ n) :
    ∃ L : Mat 2 →L[ℝ] Mat n, ‖L‖ ≤ 1 ∧ ∀ {A : Path 2} {K ε d : ℝ},
      witness A K ε d → 1 ≤ K → 0 < ε → witness (L ∘ A) K ε d := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨ContinuousLinearMap.id ℝ _,ContinuousLinearMap.norm_id_le,fun h _ _ => h⟩
  | succ n hn ih =>
    obtain ⟨L,hl,hh⟩ := ih
    have h₁ : ‖Border.place n‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro X
      rw [one_mul]
      exact Border.enlarge_le (by simp) le_rfl
    refine ⟨(Border.place n).comp L,((Border.place n).opNorm_comp_le L).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans hl),?_⟩
    intro A K ε d h hk he
    exact (hh h hk he).extend hk he hn

theorem map_cs {F : Path 2} {T : Mat 2 →L[ℝ] Mat n} (ht : ‖T‖ ≤ 1)
    (hf : cs k β M 0 1 F) (hm : 0 ≤ M) : cs k β M 0 1 (T ∘ F) :=
  (hf.map zero_lt_one T).mono (mul_le_of_le_one_left hm ht)

theorem map_gevrey {F : Path 2} {T : Mat 2 →L[ℝ] Mat n} (ht : ‖T‖ ≤ 1)
    (hf : gevrey τ M L₀ 0 1 F) : gevrey τ M L₀ 0 1 (T ∘ F) := by
  refine ⟨fun k => T.contDiff.comp_contDiffOn (hf.1 k),?_⟩
  intro k x hx
  have he : iteratedDerivWithin k (T ∘ F) (Icc 0 1) x =
      T (iteratedDerivWithin k F (Icc 0 1) x) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDerivWithin_eq_iteratedFDerivWithin,
      T.iteratedFDerivWithin_comp_left (hf.1 k _ hx) (uniqueDiffOn_Icc zero_lt_one) hx
        (i := k) le_rfl]
    rfl
  rw [he]
  exact (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (hf.2 k x hx))

end Frozen
end Crossing
