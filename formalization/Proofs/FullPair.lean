module

public import Proofs.DiagonalAlgebra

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
variable {J D B S : RMat n} {γ : ℕ → ℝ}

theorem cx_mul (X Y : RMat n) : cx (X*Y) = cx X * cx Y :=
  map_mul Complex.ofRealHom.mapMatrix _ _

theorem cx_one : cx (1 : RMat n) = 1 :=
  map_one Complex.ofRealHom.mapMatrix

def pair (D B : RMat n) := Algebra.adjoin ℂ ({cx D, cx B} : Set (Mat n))

theorem some_pair [NeZero n] (hd : nonScalar D) : ∃ B, pair D B = ⊤ := by
  obtain ⟨S,hs,ho⟩ := all_off hd
  let d := fun i : Fin n => (i.val : ℝ)
  let B := S * diagonal d * S⁻¹
  have h₁ : cx S * cx S⁻¹ = 1 := by
    rw [← cx_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),cx_one]
  have h₂ : cx S⁻¹ * cx S = 1 := by
    rw [← cx_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),cx_one]
  let L := (pair D B).comap (conjugation _ _ h₁ h₂)
  have hD : cx (S⁻¹ * D * S) ∈ L := by
    change cx S * cx (S⁻¹ * D * S) * cx S⁻¹ ∈ pair D B
    rw [cx_mul,cx_mul,← mul_assoc,← mul_assoc,h₁,one_mul,mul_assoc,h₁,mul_one]
    exact Algebra.subset_adjoin (by simp)
  have hB : diagonal (fun i : Fin n => (i.val : ℂ)) ∈ L := by
    have he : diagonal (fun i : Fin n => (i.val : ℂ)) = cx (diagonal d) := by
      ext i j
      by_cases h : i = j <;> simp [cx,d,h]
    rw [he]
    change cx S * cx (diagonal d) * cx S⁻¹ ∈ pair D B
    rw [← cx_mul,← cx_mul]
    exact Algebra.subset_adjoin (show cx B ∈ ({cx D,cx B} : Set (Mat n)) by simp)
  have hin : Function.Injective (fun i : Fin n => (i.val : ℂ)) :=
    fun i j h => Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨B,eq_top_iff.mpr ?_⟩
  intro Z _
  have hh := diagonal_full hB hin hD
    (fun i j h => Complex.ofReal_ne_zero.mpr (ho i j h)) (cx S⁻¹ * Z * cx S)
  change cx S * (cx S⁻¹ * Z * cx S) * cx S⁻¹ ∈ pair D B at hh
  rwa [← mul_assoc,← mul_assoc,h₁,one_mul,mul_assoc,h₁,mul_one] at hh

theorem lift_pair (hx : X ∈ pair D B) :
    ∃ F : RMat n → Mat n, entries F ∧ F B = X ∧ ∀ S, F S ∈ pair D S := by
  unfold pair at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | (rfl : x = cx B)
    · exact ⟨_,entries.const (cx D),rfl,fun _ => Algebra.subset_adjoin (by simp)⟩
    exact ⟨cx,entries.cx n,rfl,fun _ => Algebra.subset_adjoin (by simp)⟩
  | algebraMap r => exact ⟨_,entries.const _,rfl,fun S => (pair D S).algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,rfl,h⟩ := hx
    obtain ⟨g,hg,rfl,h'⟩ := hy
    exact ⟨fun S => f S + g S,fun i j S hS => (hf i j S hS).add (hg i j S hS),
      rfl,fun S => (pair D S).add_mem (h S) (h' S)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f,hf,rfl,h⟩ := hx
    obtain ⟨g,hg,rfl,h'⟩ := hy
    exact ⟨_,hf.mul hg,rfl,fun S => (pair D S).mul_mem (h S) (h' S)⟩

end Coupling
end Crossing
