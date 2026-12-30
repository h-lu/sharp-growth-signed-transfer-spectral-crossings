module

public import Proofs.Chain
public import Proofs.Vendor.SignElimination.PolynomialSignSetChoice2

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

abbrev Slot (n : ℕ) := Fin n × Fin n × Bool

def coordinates (Z : Mat n) : Slot n → ℝ :=
  fun (i,j,b) => if b then (Z i j).im else (Z i j).re

def readMat (z : Slot n → ℝ) : Mat n :=
  Matrix.of fun i j => ⟨z (i,j,false),z (i,j,true)⟩

@[simp] theorem read_coordinates (Z : Mat n) : readMat (coordinates Z) = Z := by
  ext i j
  rfl

@[simp] theorem coordinates_read (z : Slot n → ℝ) : coordinates (readMat z) = z := by
  funext ⟨i,j,b⟩
  cases b <;> rfl

def curveTest (w : Mat n × ℝ) : Slot n ⊕ Unit → ℝ :=
  Sum.elim (coordinates w.1) (fun _ => w.2)

def realPoly (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ t ∈ Ioo a b, u t = p.eval t

open Polynomial in
theorem complex_part (p : Polynomial ℂ) (h : p.natDegree ≤ m) (b₀ : Bool) :
    realPoly m a b (fun t => if b₀ then (p.eval (t:ℂ)).im else (p.eval (t:ℂ)).re) := by
  let u := fun i => if b₀ then (p.coeff i).im else (p.coeff i).re
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), Polynomial.C (u i) * Polynomial.X^i,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X_pow,zero_add]
    exact (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans h
  intro t _
  dsimp only
  rw [eval_eq_sum_range (p := p) (t:ℂ),eval_finsetSum]
  cases b₀ <;> simp [u,Complex.re_sum,Complex.im_sum,← Complex.ofReal_pow]

theorem test_coord (hq : polyOn m a b Q) (r : ℝ) (s : Slot n ⊕ Unit) :
    realPoly m a b (fun t => curveTest (Q t,r) s) := by
  rcases s with ⟨i,j,b₀⟩|_
  · obtain ⟨q,hq,he⟩ := hq i j
    obtain ⟨p,hp,h⟩ := complex_part (a := a) (b := b) q hq b₀
    refine ⟨p,hp,?_⟩
    intro t ht
    simpa only [curveTest,Sum.elim_inl,coordinates,he t ht] using h t ht
  exact ⟨Polynomial.C r,by simp,fun _ _ => (Polynomial.eval_C).symm⟩

theorem test_degree {ι : Type*} (p : MvPolynomial ι ℝ) :
    ∃ d : ℕ, ∀ (m : ℕ) (a b : ℝ) (c : ℝ → ι → ℝ),
      (∀ i, realPoly m a b (fun t => c t i)) →
      realPoly (d*m) a b (fun t => MvPolynomial.eval (c t) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨0,fun _ _ _ _ _ => ⟨Polynomial.C r,by simp,by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨d+e,?_⟩
    intro m a b c h
    obtain ⟨u,hu,hu'⟩ := hd m a b c h
    obtain ⟨v,hv,hv'⟩ := he m a b c h
    refine ⟨u+v,(Polynomial.natDegree_add_le _ _).trans ?_,?_⟩
    · rw [add_mul];omega
    intro t ht
    dsimp only at hu' hv' ⊢
    rw [map_add,Polynomial.eval_add,hu' t ht,hv' t ht]
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,?_⟩
    intro m a b c h
    obtain ⟨u,hu,hu'⟩ := hd m a b c h
    obtain ⟨v,hv,hv'⟩ := h i
    refine ⟨u*v,Polynomial.natDegree_mul_le.trans ?_,?_⟩
    · rw [add_mul,one_mul];omega
    intro t ht
    dsimp only at hu' hv' ⊢
    rw [map_mul,MvPolynomial.eval_X,Polynomial.eval_mul,hu' t ht,hv' t ht]

end Algebraic
end Crossing
