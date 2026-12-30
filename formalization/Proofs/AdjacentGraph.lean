module

public import Proofs.Adjacent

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

open Relation

def level (I : Index n j) := ∑ p, (I p).val

theorem closer (hj : j ≤ n) (hi : I ≠ Fin.castLEOrderEmb hj) :
    ∃ H, step I H ∧ level H < level I := by
  let S := Finset.univ.filter fun p => p.val < (I p).val
  have hs : S.Nonempty := by
    by_contra h
    apply hi
    ext p : 1
    apply Fin.ext
    exact le_antisymm (le_of_not_gt fun hh => h ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hh⟩⟩) (index_val_le I p)
  let p := S.min' hs
  have hp : p.val < (I p).val := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have he (q : Fin j) (hq : q < p) : (I q).val ≤ q.val :=
    le_of_not_gt fun hh => hq.not_ge (S.min'_le q (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hh⟩))
  let a : Fin n := ⟨(I p).val-1,lt_of_le_of_lt (Nat.sub_le _ _) (I p).isLt⟩
  let f : Fin j → Fin n := fun i => if i = p then a else I i
  have ha : a < I p := by change (I p).val - 1 < _;omega
  have hm : StrictMono f := by
    intro i l hil
    by_cases hl : l = p
    · subst l
      simp only [f,ite_eq_right hil.ne,ite_true]
      have h' := he i hil
      change (I i).val < (I p).val-1
      omega
    simp only [f,ite_eq_right hl]
    by_cases hi : i = p
    · subst i
      rw [ite_eq_left rfl]
      exact ha.trans (I.strictMono hil)
    rw [ite_eq_right hi]
    exact I.strictMono hil
  let H := OrderEmbedding.ofStrictMono f hm
  have h₁ : matchOff I H p := by
    intro q hq
    change I q = f q
    rw [show f q = I q from ite_eq_right hq]
  have h₂ : H p = a := by change f p = a;simp [f]
  refine ⟨H,⟨p,h₁,?_⟩,?_⟩
  · rw [h₂,Nat.dist]
    change (I p).val - ((I p).val-1) + ((I p).val-1-(I p).val) = 1
    omega
  apply Finset.sum_lt_sum
  · intro q _
    by_cases hq : q = p
    · rw [hq,h₂];exact ha.le
    rw [h₁ q hq]
  exact ⟨p,Finset.mem_univ _,by rw [h₂];exact ha⟩

theorem to_first (hj : j ≤ n) (I : Index n j) :
    ReflTransGen step I (Fin.castLEOrderEmb hj) := by
  by_cases hi : I = Fin.castLEOrderEmb hj
  · rw [hi]
  obtain ⟨H,hs,hh⟩ := closer hj hi
  exact .head hs (to_first hj H)
termination_by level I

theorem walk (hj : j ≤ n) (I H : Index n j) : ReflTransGen step I H := by
  have hs {I H : Index n j} (h : ReflTransGen step I H) : ReflTransGen step H I := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head h.symm ih
  exact (to_first hj I).trans (hs (to_first hj H))

end Jacobi
end Crossing

