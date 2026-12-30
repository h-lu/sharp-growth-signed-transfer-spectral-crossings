module

public import Proofs.PositiveNeighborhood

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

namespace Coupling
variable {J D B S : RMat n} {i j p q : Fin n} {γ : ℕ → ℝ}

def nonScalar (D : RMat n) := ∀ d : ℝ, D ≠ d • (1 : RMat n)

theorem some_off (hd : nonScalar D) (i : Fin n) :
    ∃ (S : RMat n) (p q : Fin n), S.det ≠ 0 ∧ p ≠ q ∧ (S⁻¹ * D * S) p q ≠ 0 := by
  by_contra! hall
  have ho (a b : Fin n) (hab : a ≠ b) : D a b = 0 := by
    simpa using hall 1 a b (by simp) hab
  apply hd (D i i)
  ext p q
  by_cases he : p = q
  · subst q
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    by_cases hp : p = i
    · rw [hp]
    have hs := hall (transvection p i 1) p i (by rw [det_transvection_of_ne _ _ hp];simp) hp
    have hl : transvection p i (-1:ℝ) * transvection p i 1 = 1 := by
      rw [transvection_mul_transvection_same _ _ hp,neg_add_cancel,transvection_zero]
    rw [Matrix.inv_eq_left_inv hl,mul_transvection_apply_same,transvection_mul_apply_same,
      transvection_mul_apply_same,ho p i hp,ho i p (Ne.symm hp)] at hs
    linarith
  rw [ho p q he,Matrix.smul_apply,Matrix.one_apply_ne he,smul_zero]

theorem exchange (h : i ≠ j) (h' : p ≠ q) :
    ∃ e : Equiv.Perm (Fin n), e i = p ∧ e j = q := by
  let f := Equiv.swap i p
  have hi : f i = p := Equiv.swap_apply_left i p
  have hj : p ≠ f j := hi ▸ f.injective.ne h
  exact ⟨f.trans (Equiv.swap (f j) q),by
    rw [Equiv.trans_apply,hi,Equiv.swap_apply_of_ne_of_ne hj h'],
    Equiv.swap_apply_left _ _⟩

theorem target_off (hd : nonScalar D) (h : i ≠ j) :
    ∃ S : RMat n, S.det ≠ 0 ∧ (S⁻¹ * D * S) i j ≠ 0 := by
  obtain ⟨S,p,q,hS,hpq,hs⟩ := some_off hd i
  obtain ⟨e,hi,hj⟩ := exchange h hpq
  let u := Equiv.refl (Fin n)
  let T := (1:RMat n).submatrix u e
  let R := (1:RMat n).submatrix e u
  have hr : R * T = 1 := by
    rw [show R * T = ((1:RMat n) * 1).submatrix e e from
      submatrix_mul_equiv _ _ _ u _,one_mul,submatrix_one_equiv]
  refine ⟨S*T,by rw [det_mul];exact mul_ne_zero hS (det_ne_zero_of_left_inverse hr),?_⟩
  rw [Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hr,← mul_assoc,
    mul_assoc R,mul_assoc R,mul_assoc R]
  have hh (M : RMat n) : R * (M * T) = M.submatrix e e := by
    rw [show R = (1:RMat n).submatrix e u from rfl,one_submatrix_mul,
      show T = (1:RMat n).submatrix u e from rfl,mul_submatrix_one]
    rfl
  rw [hh,submatrix_apply,hi,hj]
  exact hs

end Coupling
end Crossing
