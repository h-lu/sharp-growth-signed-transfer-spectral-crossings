module

public import Proofs.CofactorIndex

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
variable {d : ℕ}

def bordered (hd : P.offset+d < n) (t : Fin n) : Mat (d+1) :=
  Matrix.of fun i j => P.connector (if hi : i.val < d then ⟨i.val,by omega⟩ else t)
    (bandIdx hd j)

theorem bordered_last (hd : P.offset+d < n) (t : Fin n) (j : Fin (d+1)) :
    bordered hd t (Fin.last d) j = P.connector t (bandIdx hd j) := by
  simp [bordered]

theorem bordered_minor (hd : P.offset+d < n) (t : Fin n) (r : Fin (d+1)) :
    (bordered hd t).submatrix (Fin.last d).succAbove r.succAbove = P.deleteAt d r.val := by
  rw [deleteAt_eq hd r,Fin.succAbove_last]
  ext i j
  simp only [submatrix_apply,bordered,of_apply,Fin.val_castSucc,dite_eq_left i.isLt]
  rfl

theorem bordered_zero (hd : P.offset+d < n) (t : Fin n) (ht : t.val < d) :
    (bordered hd t).det = 0 := by
  let i : Fin (d+1) := ⟨t.val,by omega⟩
  apply Matrix.det_zero_of_row_eq (i := i) (j := Fin.last d)
  · exact Fin.ne_of_val_ne (by simpa [i] using ht.ne)
  funext j
  rw [bordered_last]
  simp [bordered,i,ht]

theorem bordered_pos (hd : P.offset+d < n) (hm : positiveMinors P.connector δ)
    (t : Fin n) (ht : t.val = d) : δ ≤ (bordered hd t).det.re := by
  let I := Fin.castLEOrderEmb (by omega : d+1 ≤ n)
  have he : bordered hd t = P.connector.submatrix I (bandIdx hd) := by
    ext i j
    simp only [bordered,of_apply,submatrix_apply]
    split
    · rfl
    congr 1
    apply Fin.ext
    change t.val = i.val
    omega
  rw [he]
  exact hm.2 (d+1) ⟨by omega,by omega⟩ I (bandIdx hd)

theorem alternation_support (P : Passage n k) (d : ℕ) : supported P.E (P.alternation d) := by
  intro i hi
  simp [alternation,hi]

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem det_action (hd : P.offset+d < n) (t : Fin n) :
    (bordered hd t).det = (-1:ℂ)^d * act P.connector (P.alternation d) t := by
  have he : act P.connector (P.alternation d) t =
      ∑ j : Fin (d+1), P.connector t (bandIdx hd j) *
        ((-1:ℂ)^j.val * (P.deleteAt d j.val).det) := by
    change (∑ i : Fin n, P.connector t i * P.alternation d i) = _
    symm
    apply Fintype.sum_of_injective (bandIdx hd) (bandIdx hd).injective
    · intro i hi
      have hh : ¬(i ∈ P.E ∧ i.val-P.offset ≤ d) := by
        rintro ⟨hi',hid⟩
        have hh := (hp.mem_E _).mp hi'
        exact hi ⟨⟨i.val-P.offset,by omega⟩,Fin.ext (by rw [band_val];simp only;omega)⟩
      simp only [alternation,WithLp.ofLp_toLp,ite_eq_right hh,mul_zero]
    exact fun j => by rw [hp.alternation_val]
  rw [he,Matrix.det_succ_row _ (Fin.last d),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [bordered_last,bordered_minor,Fin.val_last,pow_add]
  ring

end bounded
end Passage
end Crossing
