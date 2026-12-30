module

public import Crossing.Examples
public import Proofs.ProjectRows
public import Proofs.Relative
public import Proofs.Singular

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem residual_one {n : ℕ} (G : Groups n) : residualRows G 1 = 1 := by
  ext i j
  rw [residualRows, Matrix.of_apply, one_mul, Matrix.sub_apply, sub_eq_self, priorProjection,
    Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hk : G.group k.val < G.group i := (Finset.mem_filter.mp k.property).2
  have he : k.val ≠ i := fun h => hk.ne (congrArg G.group h)
  apply mul_eq_zero_of_left
  rw [Matrix.conjTranspose_apply]
  change star ((1 : Mat n) k.val i) = 0
  rw [Matrix.one_apply_ne he, star_zero]

theorem residual_lower {n : ℕ} {G : Groups n} {Z : Mat n}
    (hl : G.lower Z) (hz : Z.det ≠ 0) : residualRows G Z = G.diag Z := by
  simpa only [residual_one, mul_one] using
    (residual_covariant hl hz (Z := 1) (by simp))

namespace Shear
open Examples

/-- Two real diagonal entries followed by a lower off-diagonal entry. -/
def tri (a b c : ℝ) : Mat 2 := !![(a:ℂ), 0; (c:ℂ), (b:ℂ)]

variable {a b c d e f : ℝ}

theorem tri_add : tri a b c + tri d e f = tri (a+d) (b+e) (c+f) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri]

theorem tri_sub : tri a b c - tri d e f = tri (a-d) (b-e) (c-f) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri]

theorem tri_smul : d • tri a b c = tri (d*a) (d*b) (d*c) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri,Complex.real_smul]

theorem tri_mul : tri a b c * tri d e f = tri (a*d) (b*e) (c*d+b*f) := by
  simp [tri]

@[simp] theorem tri_one : tri 1 1 0 = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri]

@[simp] theorem tri_zero : tri 0 0 0 = 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri]

theorem tri_det (ha : 0 < a) (hb : 0 < b) (c : ℝ) : (tri a b c).det ≠ 0 := by
  simp [tri, Matrix.det_fin_two, ha.ne',hb.ne']

theorem tri_inverse (ha : 0 < a) (hb : 0 < b) :
    (tri a b 0)⁻¹ = tri a⁻¹ b⁻¹ 0 := by
  apply Matrix.inv_eq_right_inv
  simp [tri_mul,ha.ne',hb.ne']

theorem tri_real (a b c : ℝ) : realMat (tri a b c) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tri]

theorem tri_residual (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    residualRows (twoGroups 2) (tri a b c) = tri a b 0 := by
  have hl : (twoGroups 2).lower (tri a b c) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [twoGroups,tri]
  rw [residual_lower hl (tri_det ha hb c)]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Groups.diag,twoGroups,tri]


theorem tri_diagonal (a b : ℝ) : tri a b 0 = Matrix.diagonal ![(a:ℂ),(b:ℂ)] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri,Matrix.diagonal]

theorem norm_diag (a b : ℝ) : ‖tri a b 0‖ = max |a| |b| := by
  rw [tri_diagonal, Matrix.l2_opNorm_diagonal]
  have h := show 0 ≤ max |a| |b| from le_trans (abs_nonneg a) (le_max_left _ _)
  apply le_antisymm ((pi_norm_le_iff_of_nonneg h).mpr ?_)
  · apply max_le
    · simpa using norm_le_pi_norm ![(a:ℂ),(b:ℂ)] 0
    · simpa using norm_le_pi_norm ![(a:ℂ),(b:ℂ)] 1
  · intro i
    fin_cases i <;> simp

theorem norm_lower (c : ℝ) : ‖tri 0 0 c‖ = |c| := by
  have he : (tri 0 0 c)ᴴ * tri 0 0 c = tri (c*c) 0 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [tri, Matrix.mul_apply, Fin.sum_univ_two]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (tri 0 0 c)
  rw [he,norm_diag,abs_zero,max_eq_left (abs_nonneg _),abs_mul] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [pow_two,pow_two,h])

theorem tri_bound (a b c : ℝ) : ‖tri a b c‖ ≤ max |a| |b| + |c| := by
  simpa only [tri_add, add_zero,zero_add,norm_diag,norm_lower] using
    norm_add_le (tri a b 0) (tri 0 0 c)

theorem act_first (a b c : ℝ) (v : Vec 2) :
    act (tri a b c) v 0 = (a:ℂ) * v 0 := by
  change (∑ k, tri a b c 0 k * v k) = _
  simp [Fin.sum_univ_two,tri]

theorem act_second (a b c : ℝ) (v : Vec 2) :
    act (tri a b c) v 1 = (c:ℂ) * v 0 + (b:ℂ) * v 1 := by
  change (∑ k, tri a b c 1 k * v k) = _
  simp [Fin.sum_univ_two,tri]

theorem act_sq (a b c : ℝ) (v : Vec 2) :
    ‖act (tri a b c) v‖^2 = ‖(a:ℂ) * v 0‖^2 + ‖(c:ℂ) * v 0 + (b:ℂ) * v 1‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, act_first, act_second]

theorem act_coord_sq (a b c : ℝ) :
    ‖act (tri a b c) (coord 2 0)‖ ^ 2 = a^2+c^2 := by
  rw [act_sq]
  simp [coord, sq_abs]

theorem norm_first : ‖coord 2 0‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two,coord]

theorem tri_le_first (a b c : ℝ) : a^2 + c^2 ≤ ‖tri a b c‖^2 := by
  rw [← act_coord_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_first, mul_one] using norm_act_le (tri a b c) (coord 2 0)

end Shear
end Crossing
