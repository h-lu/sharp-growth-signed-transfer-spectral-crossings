module

public import Proofs.TestCount

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

namespace Algebraic

def below (x : ℝ) := (Iic x).indicator (fun _ => (1:ℝ))

theorem below_eq (x t : ℝ) : below x t = if t ≤ x then 1 else 0 := by
  simp [below,Set.indicator]

theorem below_int (x a b : ℝ) : IntervalIntegrable (below x) volume a b := by
  exact ⟨(integrableOn_const (by simp [Real.volume_Ioc])).indicator measurableSet_Iic,
    (integrableOn_const (by simp [Real.volume_Ioc])).indicator measurableSet_Iic⟩

theorem below_mass (hx : |x| ≤ H) : ∫ t in -H..H, below x t = x+H := by
  unfold below Set.Iic
  rw [intervalIntegral.integral_indicator (show x ∈ Icc (-H) H from abs_le.mp hx),
    intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_neg_eq_add]

theorem below_mono (h : x ≤ y) (t : ℝ) : below x t ≤ below y t := by
  rw [below_eq,below_eq]
  split_ifs <;> linarith

theorem coarea (hx : |x| ≤ H) (hy : |y| ≤ H) :
    ∫ t in -H..H, |below x t - below y t| = |x-y| := by
  rcases le_total y x with h|h
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (below_mono h _))]
    rw [intervalIntegral.integral_sub (below_int _ _ _) (below_int _ _ _),below_mass hx,
      below_mass hy,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (below_mono h _))]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_sub (below_int _ _ _) (below_int _ _ _),
    below_mass hx,below_mass hy,abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem charge {E : Finset ℝ} {u : ℕ → ℝ} (hu : StrictMonoOn u (Icc 0 k))
    {v : ℕ → ℝ} (t : ℝ)
    (h : ∀ i < k, ¬hits E (u i) (u (i+1)) → (t ≤ v i ↔ t ≤ v (i+1))) :
    (∑ i ∈ Finset.range k, |below (v (i+1)) t - below (v i) t|) ≤ E.card*2 := by
  let f := fun (i : ℕ) (r : ℝ) => if r ∈ Icc (u i) (u (i+1)) then (1:ℝ) else 0
  calc
    _ ≤ ∑ i ∈ Finset.range k, ∑ r ∈ E, f i r := by
      apply Finset.sum_le_sum
      intro i hi
      have hp (r) (_ : r ∈ E) : 0 ≤ f i r := by unfold f;split <;> norm_num
      by_cases he : hits E (u i) (u (i+1))
      · obtain ⟨r,hr,hx⟩ := he
        apply le_trans _ (Finset.single_le_sum hp hr)
        rw [below_eq,below_eq,show f i r = 1 from ite_eq_left hx]
        split_ifs <;> norm_num
      rw [below_eq,below_eq,if_congr (h _ (Finset.mem_range.mp hi) he) rfl rfl,sub_self,abs_zero]
      exact Finset.sum_nonneg hp
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := E) (fun r _ => point_count hu r))

end Algebraic
end Crossing
