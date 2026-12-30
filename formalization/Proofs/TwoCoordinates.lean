module

public import Proofs.CofactorData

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

namespace Passage
variable {ω : ℝ}

def firstE (h : P.offset+1 < n) : Fin n := ⟨P.offset,by omega⟩
def secondE (h : P.offset+1 < n) : Fin n := ⟨P.offset+1,h⟩

theorem J_apply (h : P.offset+1 < n) (v : Vec n) (i : Fin n) :
    act P.J₀ v i = if i = secondE h then v (firstE h)
      else if i = firstE h then -v (secondE h) else 0 := by
  change (∑ j : Fin n, P.J₀ i j * v j) = _
  have he (j : Fin n) : P.J₀ i j = if i = secondE h ∧ j = firstE h then 1
      else if i = firstE h ∧ j = secondE h then -1 else 0 := by
    simp only [J₀,rotationUnit,of_apply,Fin.ext_iff,firstE,secondE]
  have hne : firstE h ≠ secondE h := by simp [Fin.ext_iff,firstE,secondE]
  by_cases hi : i = secondE h
  · subst i
    simp [he,hne.symm,ite_mul]
  by_cases hi' : i = firstE h
  · subst i
    simp [he,hi,ite_mul]
  simp [he,hi,hi']

theorem J_twice (h : P.offset+1 < n) (v : Vec n) (i : Fin n) :
    act P.J₀ (act P.J₀ v) i = if i = firstE h ∨ i = secondE h then -v i else 0 := by
  have hne : firstE h ≠ secondE h := by simp [Fin.ext_iff,firstE,secondE]
  simp only [J_apply h,hne,hne.symm]
  split_ifs <;> aesop

theorem J_thrice (h : P.offset+1 < n) (v : Vec n) :
    act P.J₀ (act P.J₀ (act P.J₀ v)) = -act P.J₀ v := by
  ext i
  rw [J_apply h (act P.J₀ (act P.J₀ v)),J_twice h,J_twice h]
  simp only [PiLp.neg_apply,J_apply h]
  split_ifs <;> simp_all

theorem J_row (h : P.offset+1 < n) (v : Vec n) (i : Fin n) :
    act P.connector (act P.J₀ v) i = P.connector i (secondE h) * v (firstE h) -
      P.connector i (firstE h) * v (secondE h) := by
  change (∑ j : Fin n, P.connector i j * act P.J₀ v j) = _
  have he (j : Fin n) : act P.J₀ v j =
      (if j = secondE h then v (firstE h) else 0) - (if j = firstE h then v (secondE h) else 0) := by
    have hne : firstE h ≠ secondE h := by simp [Fin.ext_iff,firstE,secondE]
    rw [J_apply h]
    split_ifs <;> simp_all
  simp only [he,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem before_vanish (hv : act (rows P.connector (P.G.before j)) v = 0)
    (hij : i < j) : P.amplitude i v = 0 := by
  rw [act_restrict] at hv
  rw [amplitude,act_restrict]
  ext t
  have ht : t.val ∈ P.G.before j := Groups.mem_before.mpr ((Groups.group_part t).trans_lt hij)
  exact congrArg (fun z : Vect (P.G.before j) => z ⟨t.val,ht⟩) hv

end Passage
end Crossing
