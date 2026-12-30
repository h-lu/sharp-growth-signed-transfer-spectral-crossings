module

public import Proofs.CountThreshold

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
open OAI.Release061

theorem coarea_bound {u : ℕ → ℝ} (hH : 0 ≤ H) (hv : ∀ i ≤ k, |u i| ≤ H)
    (hh : ∀ t : ℝ, (∑ i ∈ Finset.range k, |below (u (i+1)) t - below (u i) t|) ≤ C) :
    (∑ i ∈ Finset.range k, |u (i+1) - u i|) ≤ 2*H*C := by
  let F := fun i t => |below (u (i+1)) t - below (u i) t|
  have he (i : ℕ) (_ : i ∈ Finset.range k) : IntervalIntegrable (F i) volume (-H) H :=
    ((below_int _ _ _).sub (below_int _ _ _)).abs
  have hm : ∑ i ∈ Finset.range k, |u (i+1)-u i| =
      ∫ t in -H..H, ∑ i ∈ Finset.range k, F i t := by
    rw [intervalIntegral.integral_finsetSum he]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (coarea (hv _ hi') (hv i hi'.le)).symm
  rw [hm]
  simp_rw [← Finset.sum_apply]
  apply (intervalIntegral.integral_mono_on (neg_le_self hH)
    (IntervalIntegrable.sum _ he) (intervalIntegrable_const (c := C)) (fun x _ => by rw [Finset.sum_apply];exact hh x)).trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem scalar_count {S : Set (Mat n × ℝ)} (hS : PolynomialSignSet curveTest S) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (a b : ℝ),
      pieces P p Q a b → ∀ (v : ℝ → ℝ),
      (∀ x ∈ Icc a b, |v x| ≤ H ∧ ∀ r, ((Q x,r) ∈ S ↔ r ≤ v x)) →
      ∀ (k : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Icc 0 k) → (∀ i ≤ k, u i ∈ Icc a b) →
        (∑ i ∈ Finset.range k, |v (u (i+1))-v (u i)|) ≤ D*(1+pieceCost P p) := by
  obtain ⟨C,hC,h⟩ := test_count hS
  refine ⟨2*H*(C*2),by positivity,?_⟩
  intro P p Q a b hq v hv k u hu hmem
  rw [mul_assoc (2*H),mul_right_comm C]
  apply coarea_bound (u := fun i => v (u i)) hH (fun _ hi => (hv _ (hmem _ hi)).1)
  intro r
  obtain ⟨E,hE,he⟩ := h _ _ _ _ _ hq r
  apply le_trans _ (mul_le_mul_of_nonneg_right hE (by norm_num : (0:ℝ) ≤ 2))
  apply charge hu (v := fun i => v (u i))
  intro i hi hn
  have h₁ := hmem i hi.le
  have h₂ := hmem (i+1) hi
  rw [← (hv _ h₁).2,← (hv _ h₂).2]
  exact he _ h₁ _ ⟨(hu ⟨Nat.zero_le _,hi.le⟩ ⟨Nat.zero_le _,hi⟩ (Nat.lt_succ_self i)).le,
    h₂.2⟩ hn

end Algebraic
end Crossing
