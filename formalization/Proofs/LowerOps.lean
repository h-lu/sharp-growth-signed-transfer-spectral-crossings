module

public import Proofs.BorderFlow
public import Proofs.Triangle

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Border
open Matrix
variable {n j m : ℕ} {A B : Mat n} {z w : ℂ} {v : Vec n}
  {F : Path n} {ε s ρ M L a b x r : ℝ}

variable {u : Vec n}

theorem lower_add (z w : ℂ) (u v : Vec n) (A B : Mat n) :
    lower z u A + lower w v B = lower (z+w) (u+v) (A+B) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem lower_smul (r : ℝ) (z : ℂ) (v : Vec n) (A : Mat n) :
    r • lower z v A = lower (r • z) (r • v) (r • A) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem lower_mul (z w : ℂ) (u v : Vec n) (A B : Mat n) :
    lower z u A * lower w v B = lower (z*w) (w • u + act A v) (A * B) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ]
  rename_i i
  change u i * w + ∑ j, A i j * v j = w * u i + ∑ j, A i j * v j
  rw [mul_comm]

def lowerMap (n : ℕ) : ℝ × Vec n × Mat n →L[ℝ] Mat (n+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => lower p.1 p.2.1 p.2.2
    map_add' := by intro p q; simp [lower_add]
    map_smul' := by intro r p; simp [lower_smul] }

theorem lower_smooth {k : WithTop ℕ∞} {f : ℝ → ℝ} {g : ℝ → Vec n}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (fun t => lower (f t) (g t) (F t)) :=
  (lowerMap n).contDiff.comp (hf.prodMk (hg.prodMk hF))

theorem lower_deriv {f : ℝ → ℝ} {g : ℝ → Vec n} (hf : HasDerivAt f r x)
    (hg : HasDerivAt g v x) (hF : HasDerivAt F A x) :
    HasDerivAt (fun t => lower (f t) (g t) (F t)) (lower r v A) x :=
  (lowerMap n).hasFDerivAt.comp_hasDerivAt x (hf.prodMk (hg.prodMk hF))

theorem lower_real (r : ℝ) (hv : realVec v) (h : realMat A) :
    realMat (lower r v A) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hv _,h _ _]

theorem lower_residual (h : (lower z v A).det ≠ 0) :
    residualRows (Examples.twoGroups (n+1)) (lower z v A) = enlarge z A := by
  have hl : (Examples.twoGroups (n+1)).lower (lower z v A) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Examples.twoGroups] at *
  rw [residual_lower hl h]
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [enlarge,Groups.diag,Examples.twoGroups]

def tail (y : Vec (n+1)) : Vec n := WithLp.toLp 2 fun i => y i.succ

theorem split_norm (y : Vec (n+1)) : ‖y‖^2 = ‖y 0‖^2 + ‖tail y‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  rfl

theorem lower_act (z : ℂ) (v : Vec n) (A : Mat n) (y : Vec (n+1)) :
    act (lower z v A) y 0 = z*y 0 ∧ tail (act (lower z v A) y) = y 0 • v + act A (tail y) := by
  constructor
  · change ∑ j, lower z v A 0 j * y j = _
    simp [Fin.sum_univ_succ]
  · ext i : 1
    change ∑ j, lower z v A i.succ j * y j = y 0 * v i + ∑ j, A i j * y j.succ
    simp [Fin.sum_univ_succ,mul_comm]

theorem lower_vector (z : ℂ) (v : Vec n) (A : Mat n) :
    ‖act (lower z v A) (coord (n+1) 0)‖^2 = ‖z‖^2 + ‖v‖^2 := by
  have hh : tail (coord (n+1) 0) = (0 : Vec n) := by ext i; simp [tail,coord]
  rw [split_norm,(lower_act ..).1,(lower_act ..).2,hh,act_zero]
  simp [coord]


theorem lower_ge (z : ℂ) (v : Vec n) (A : Mat n) :
    ‖z‖ ≤ ‖lower z v A‖ ∧ ‖v‖ ≤ ‖lower z v A‖ := by
  have h := norm_act_le (lower z v A) (coord (n+1) 0)
  rw [norm_coord (Nat.zero_lt_succ _),mul_one] at h
  have hs := lower_vector z v A
  exact ⟨le_trans (by nlinarith [norm_nonneg (act (lower z v A) (coord (n+1) 0)),sq_nonneg ‖v‖]) h,
    le_trans (by nlinarith [norm_nonneg (act (lower z v A) (coord (n+1) 0)),sq_nonneg ‖z‖]) h⟩

theorem enlarge_le (hz : ‖z‖ ≤ M) (ha : ‖A‖ ≤ M) : ‖enlarge z A‖ ≤ M := by
  have hm := (norm_nonneg z).trans hz
  apply norm_matrix_bound _ hm
  intro v
  change ‖act (lower z 0 A) v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [split_norm,(lower_act ..).1,(lower_act ..).2,smul_zero,zero_add,norm_mul,
    mul_pow M,split_norm v,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_act_le _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) 2)

theorem lower_le (hz : ‖z‖ ≤ M) (ha : ‖A‖ ≤ M) (v : Vec n) :
    ‖lower z v A‖ ≤ M + ‖v‖ := by
  have he : lower z v A = enlarge z A + lower 0 v 0 := by simp [enlarge,lower_add]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (enlarge_le hz ha) ?_)
  apply norm_matrix_bound _ (norm_nonneg _)
  intro y
  change ‖act (lower 0 v 0) y‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hz' : act (0 : Mat n) (tail y) = 0 := by simp [act]
  rw [split_norm,(lower_act ..).1,(lower_act ..).2,hz',add_zero,zero_mul,norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add,norm_smul,mul_comm ‖v‖]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (PiLp.norm_apply_le _ _) (norm_nonneg _)) 2

theorem lower_first (z : ℂ) (v : Vec n) (A : Mat n) :
    ‖z‖ ≤ ‖act (lower z v A) (coord (n+1) 0)‖ ∧
    ‖v‖ ≤ ‖act (lower z v A) (coord (n+1) 0)‖ ∧
    ‖act (lower z v A) (coord (n+1) 0)‖ ≤ ‖z‖ + ‖v‖ := by
  have hh := lower_vector z v A
  have ht := norm_nonneg (act (lower z v A) (coord (n+1) 0))
  constructor
  · nlinarith [sq_nonneg ‖v‖]
  constructor
  · nlinarith [sq_nonneg ‖z‖]
  · nlinarith [norm_nonneg z,norm_nonneg v]

end Border
end Crossing
