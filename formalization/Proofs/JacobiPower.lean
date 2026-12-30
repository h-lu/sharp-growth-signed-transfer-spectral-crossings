module

public import Proofs.AdjacentGraph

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

namespace Jacobi
variable {J : RMat n} {I H : Index n j} {p q : Fin j}

open scoped ComplexOrder Classical

def adj (J : RMat n) (j : ℕ) : Compound n j :=
  additive j (cx J) + ‖additive j (cx J)‖ • (1 : Compound n j)

theorem diff (h : I ≠ H) (hm : matchOff I H p) : I p ≠ H p := by
  intro hp
  apply h
  ext q : 1
  by_cases hq : q = p
  · rwa [hq]
  exact hm q hq

theorem off_nonneg (hj : tridiagonal J) (h : I ≠ H) (p : Fin j) :
    0 ≤ if matchOff I H p then (J (I p) (H p) : ℂ) else 0 := by
  split_ifs with hm
  · refine Complex.nonneg_iff.mpr ⟨?_,rfl⟩
    change 0 ≤ J (I p) (H p)
    have hn : (I p).val ≠ (H p).val := fun e => diff h hm (Fin.ext e)
    rcases Nat.eq_or_lt_of_le (show 1 ≤ Nat.dist (I p).val (H p).val by
      unfold Nat.dist;omega) with he|he
    · exact ((hj _ _).1 he.symm).le
    exact ((hj _ _).2 he).ge
  exact le_rfl

theorem adj_nonneg (hj : tridiagonal J) (I H : Index n j) : 0 ≤ adj J j I H := by
  unfold adj
  rw [Matrix.add_apply,Matrix.smul_apply]
  by_cases h : I = H
  · subst H
    rw [Matrix.one_apply_eq,Complex.nonneg_iff,Complex.add_re,Complex.add_im]
    have hr := (Complex.abs_re_le_norm _).trans (entry_le (additive j (cx J)) I I)
    constructor
    · simp only [Complex.real_smul,Complex.ofReal_re,mul_one]
      linarith [(abs_le.mp hr).1]
    rw [formula hj,Complex.im_sum]
    simp [apply_ite Complex.im]
  rw [Matrix.one_apply_ne h,smul_zero,add_zero,formula hj]
  exact Finset.sum_nonneg fun p _ => off_nonneg hj h p

theorem adj_step (hj : tridiagonal J) (h : step I H) : 0 < adj J j I H := by
  rw [adj,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne h.ne,smul_zero,add_zero,
    formula hj]
  refine Finset.sum_pos' (fun p _ => off_nonneg hj h.ne p) ?_
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,Finset.mem_univ _,by rw [ite_eq_left hp];exact Complex.pos_iff.mpr ⟨(hj _ _).1 he,rfl⟩⟩

theorem power_nonneg (hj : tridiagonal J) (l : ℕ) (I H : Index n j) :
    0 ≤ (adj J j ^ l) I H := by
  induction l generalizing H with
  | zero => rw [pow_zero,Matrix.one_apply];split <;> simp
  | succ l ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih p) (adj_nonneg hj p H)

theorem power_positive (hj : tridiagonal J) (hn : j ≤ n) (I H : Index n j) :
    ∃ l : ℕ, 0 < (adj J j ^ l) I H := by
  have h := walk hn I H
  induction h with
  | refl => exact ⟨0,by simp⟩
  | @tail H K _ he ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨l+1,?_⟩
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_pos' (fun p _ => mul_nonneg (power_nonneg hj _ _ _) (adj_nonneg hj _ _))
      ⟨H,Finset.mem_univ _,mul_pos hl (adj_step hj he)⟩


theorem exp_positive (hj : tridiagonal J) (hn : j ≤ n) (I H : Index n j)
    (ht : 0 < t) : 0 < NormedSpace.exp (t • adj J j) I H := by
  let X := t • adj J j
  have hs := (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).of_norm
  change 0 < getEntry I H (NormedSpace.exp X)
  rw [NormedSpace.exp_eq_tsum ℝ,(getEntry I H).map_tsum hs]
  obtain ⟨l,hl⟩ := power_positive hj hn I H
  have hp (l : ℕ) : 0 < (((l.factorial:ℝ)⁻¹ * t^l : ℝ) : ℂ) :=
    Complex.pos_iff.mpr ⟨by rw [Complex.ofReal_re];positivity,rfl⟩
  refine ((getEntry I H).summable hs).tsum_pos (fun m => ?_) l ?_
  · change 0 ≤ ((m.factorial:ℝ)⁻¹ • (t • adj J j)^m) I H
    rw [smul_pow,smul_smul,Matrix.smul_apply,Complex.real_smul]
    exact mul_nonneg (hp m).le (power_nonneg hj m I H)
  change 0 < ((l.factorial:ℝ)⁻¹ • (t • adj J j)^l) I H
  rw [smul_pow,smul_smul,Matrix.smul_apply,Complex.real_smul]
  exact mul_pos (hp l) hl

end Jacobi
end Crossing
