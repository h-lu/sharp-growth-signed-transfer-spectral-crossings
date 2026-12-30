module

public import Proofs.AnalyticEntries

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

variable {d : Fin n → ℂ} {L : Subalgebra ℂ (Mat n)}

theorem projection_product (hd : diagonal d ∈ L) (s : Finset (Fin n)) :
    diagonal (fun p => ∏ q ∈ s, (d p - d q)) ∈ L := by
  induction s using Finset.induction_on with
  | empty => simpa using L.one_mem
  | @insert q s hq ih =>
    have h₁ : diagonal (fun p => d p - d q) ∈ L := by
      rw [← diagonal_sub]
      apply L.sub_mem hd
      have he : diagonal (fun _ : Fin n => d q) = d q • (1 : Mat n) := by
        ext i j
        simp [diagonal_apply,Matrix.one_apply]
      rw [he]
      exact L.smul_mem L.one_mem _
    simp only [Finset.prod_insert hq]
    rw [← diagonal_mul_diagonal]
    exact L.mul_mem h₁ ih

theorem rescale {u : ℂ} (h : Matrix.single i j u ∈ L) (hu : u ≠ 0) (c : ℂ) :
    Matrix.single i j c ∈ L := by
  simpa only [Matrix.smul_single,smul_eq_mul,div_mul_cancel₀ c hu] using L.smul_mem h (c/u)

theorem projection_unit (hd : diagonal d ∈ L) (hin : Function.Injective d) (i : Fin n) :
    Matrix.single i i (1:ℂ) ∈ L := by
  let s := Finset.univ.erase i
  let w := fun p => ∏ q ∈ s, (d p - d q)
  have he : w = Pi.single i (w i) := by
    funext p
    by_cases hp : p = i
    · subst p;rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hp]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hp,Finset.mem_univ _⟩) (sub_self _)
  have h₁ : diagonal w ∈ L := projection_product hd s
  rw [he,diagonal_single] at h₁
  exact rescale h₁ (Finset.prod_ne_zero_iff.mpr fun q hq =>
    sub_ne_zero.mpr (hin.ne (Finset.mem_erase.mp hq).1.symm)) _

theorem diagonal_full (hd : diagonal d ∈ L) (hin : Function.Injective d)
    (hx : X ∈ L) (hn : ∀ i j, i ≠ j → X i j ≠ 0) (Z : Mat n) : Z ∈ L := by
  rw [matrix_eq_sum_single Z]
  refine L.sum_mem fun i _ => L.sum_mem fun j _ => ?_
  have hi := projection_unit hd hin i
  by_cases h : i = j
  · subst j;exact rescale hi one_ne_zero _
  have hh := L.mul_mem (L.mul_mem hi hx) (projection_unit hd hin j)
  rw [single_mul_mul_single,one_mul,mul_one] at hh
  exact rescale hh (hn _ _ h) _

def conjugation (X Z : Mat n) (hx : X*Z = 1) (hz : Z*X = 1) : Mat n →ₐ[ℂ] Mat n where
  toFun M := X * M * Z
  map_one' := by rw [mul_one,hx]
  map_zero' := by simp
  map_add' M N := by rw [mul_add,add_mul]
  map_mul' M N := by
    simp only [mul_assoc]
    rw [← mul_assoc Z X,hz,one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,hx]

end Coupling
end Crossing
