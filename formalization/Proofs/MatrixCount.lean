module

public import Proofs.ScalarCount
public import Proofs.MaxRows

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
open OAI.Release061

def box (H : ℝ) (X : Mat n) := ∀ s, |coordinates X s| ≤ H

theorem box_of_norm (hx : ‖X‖ ≤ H) : box H X := by
  rintro ⟨i,j,b⟩
  cases b
  · exact (Complex.abs_re_le_norm _).trans ((entry_le X i j).trans hx)
  exact (Complex.abs_im_le_norm _).trans ((entry_le X i j).trans hx)

theorem box.bound (h : box H X) (hH : 0 ≤ H) : ‖X‖ ≤ matrixCost n * (H + H) := by
  apply norm_of_entries (by positivity)
  intro i j
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (h (i,j,false)) (h (i,j,true)))

theorem coord_distance (X Z : Mat n) :
    ‖X-Z‖ ≤ (2*matrixCost n) * ∑ s, |coordinates X s - coordinates Z s| := by
  let h := ∑ s, |coordinates X s - coordinates Z s|
  have hh : box h (X-Z) := by
    intro i
    apply le_trans _ (Finset.single_le_sum (f := fun s => |coordinates X s-coordinates Z s|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rcases i with ⟨u,v,b⟩
    cases b <;> exact le_rfl
  apply (hh.bound (by unfold h;positivity)).trans_eq
  change _ = 2*matrixCost n*h
  ring

def variation (A : Path n) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, ‖A (u (i+1)) - A (u i)‖

theorem matrix_count {S : Slot n → Set (Mat n × ℝ)}
    (hS : ∀ s, PolynomialSignSet curveTest (S s)) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (a b : ℝ),
      pieces P p Q a b → ∀ Y : Path n,
      (∀ x ∈ Icc a b, box H (Y x) ∧ ∀ s r, ((Q x,r) ∈ S s ↔ r ≤ coordinates (Y x) s)) →
      ∀ (k : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Icc 0 k) → (∀ i ≤ k, u i ∈ Icc a b) →
        variation Y u k ≤ D*(1+pieceCost P p) := by
  choose C hC h using fun s => scalar_count (hS s) hH
  have hc : 0 ≤ ∑ s, C s := Finset.sum_nonneg fun i _ => hC i
  have hk := matrixCost_pos n
  refine ⟨(2*matrixCost n)*∑ s, C s,by positivity,?_⟩
  intro P p Q a b hq Y hY k u hu hmem
  apply le_trans (Finset.sum_le_sum (s := Finset.range k)
    (fun i _ => coord_distance (Y (u (i+1))) (Y (u i))))
  rw [← Finset.mul_sum,Finset.sum_comm,mul_assoc (2*matrixCost n),Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  exact h s _ _ _ _ _ hq (fun x => coordinates (Y x) s) (fun x hx =>
    ⟨(hY x hx).1 s,(hY x hx).2 s⟩) k u hu hmem

end Algebraic
end Crossing
