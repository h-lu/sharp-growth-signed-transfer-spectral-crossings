module

public import Proofs.Nodes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem entry_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  let e : Vect κ := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e,PiLp.norm_single]
  have ha : act A e i = A i j := by
    change (A *ᵥ e.ofLp) i = _
    rw [show e.ofLp = Pi.single j 1 from PiLp.ofLp_single (β := fun _ : κ => ℂ) 2 j (1:ℂ), Matrix.mulVec_single_one]
    rfl
  rw [← ha]
  exact (PiLp.norm_apply_le (act A e) i).trans ((norm_act_le A e).trans_eq (by rw [he,mul_one]))

def matrixCost (n : ℕ) : ℝ := 1 + ‖ofEntries (Fin n) (Fin n)‖
theorem matrixCost_pos (n : ℕ) : 0 < matrixCost n := by unfold matrixCost; positivity

theorem norm_of_entries {n : ℕ} {A : Mat n} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ matrixCost n * K := by
  let f := fun i j => A i j
  have hf : ‖f‖ ≤ K := (pi_norm_le_iff_of_nonneg hK).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hK).mpr (h i)
  exact ((ofEntries (Fin n) (Fin n)).le_opNorm f).trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) hf (norm_nonneg _) (matrixCost_pos _).le)

namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

abbrev Pick (n : ℕ) := Fin n → Fin n × Fin n

def stack (R : Fin n → Mat n) (p : Pick n) : Mat n :=
  Matrix.of fun i j => R (p i).1 (p i).2 j

variable {R Q : Fin n → Mat n} {p : Pick n}

theorem stack_mul (R : Fin n → Mat n) (p : Pick n) (Z : Mat n) :
    stack R p * Z = stack (fun i => R i * Z) p := by
  ext i j
  rfl

theorem stack_sub (R Q : Fin n → Mat n) (p : Pick n) :
    stack R p - stack Q p = stack (fun i => R i - Q i) p := rfl

theorem stack_bound (p : Pick n) (hK : 0 ≤ K) (h : ∀ i, ‖R i‖ ≤ K) :
    ‖stack R p‖ ≤ matrixCost n * K :=
  norm_of_entries hK fun i j => (entry_le (R (p i).1) (p i).2 j).trans (h _)

theorem stack_update (R : Fin n → Mat n) (p : Pick n) (k i j : Fin n) :
    stack R (Function.update p j (k,i)) = (stack R p).updateRow j (R k i) := by
  ext a b
  by_cases h : a = j <;> simp [stack,Matrix.updateRow_apply,h]

theorem max_row_bound (hd : (stack R p).det ≠ 0)
    (hm : ∀ q : Pick n, ‖(stack R q).det‖ ≤ ‖(stack R p).det‖) (k i j : Fin n) :
    ‖(R k * (stack R p)⁻¹) i j‖ ≤ 1 := by
  let S := stack R p
  let c := (R k * S⁻¹) i
  have he : R k i = ∑ l, c l • S l := by
    funext a
    rw [Finset.sum_apply]
    change R k i a = (R k * S⁻¹ * S) i a
    rw [mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  have hb := hm (Function.update p j (k,i))
  rw [stack_update,he,Matrix.det_updateRow_sum,smul_eq_mul,norm_mul] at hb
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hb) (norm_pos_iff.mpr hd)

theorem pick_exists [NeZero n] (R : Fin n → Mat n) (hR : ∀ i, (R i).det ≠ 0) :
    ∃ p : Pick n, (stack R p).det ≠ 0 ∧ ∀ i, ‖R i * (stack R p)⁻¹‖ ≤ matrixCost n := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Pick n => ‖(stack R p).det‖) Finset.univ_nonempty
  have hd : (stack R p).det ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr (hR 0)).trans_le
    (hp (fun i => (0,i)) (Finset.mem_univ _)))
  refine ⟨p,hd,?_⟩
  intro i
  simpa only [mul_one] using (norm_of_entries zero_le_one
    (max_row_bound hd (fun q => hp q (Finset.mem_univ _)) i))

end Adapt
end Crossing
