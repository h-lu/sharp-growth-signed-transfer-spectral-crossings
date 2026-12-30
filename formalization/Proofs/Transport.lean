module

public import Proofs.Coordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

def changeCost (n : ℕ) (K : ℝ) :=
  matrixCost n * (n * ((weightBound n * (1+spread n+K)^(n-1)) * (matrixCost n + invCost n)))

theorem changeCost_nonneg (n : ℕ) (hk : 0 ≤ K) : 0 ≤ changeCost n K := by
  have := matrixCost_pos n
  have := weightBound_pos n
  have := invCost_pos n
  have := spread_pos n
  unfold changeCost
  positivity

namespace Nodes
variable (D : Nodes B η)

def factor (Y : Mat n) (w : ℂ) (i : Fin n) :=
  D.weight i * ((η:ℂ) * dropProd D.points i w / (pencil Y w).det)

theorem new_slot (hη : 0 < η) (Y : Mat n) (w : ℂ) :
    slot Y Y η w = ∑ i, D.factor Y w i • slot B Y η (D.points i) := by
  rw [slot,adj_interpolate Y (D.inj hη),Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adj_from_slot hη (D.det_ne hη i),smul_smul,smul_smul]
  congr 1
  unfold factor weight
  have hη' : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  simp only [div_eq_mul_inv]
  conv_rhs => ring_nf
  field_simp

theorem factor_bound (hη : 0 < η) (hK : 0 ≤ K) (hp : paired B Y (K*η)) {w : ℂ}
    (hw : Crossing.away Y w η) (i : Fin n) :
    ‖D.factor Y w i‖ ≤ weightBound n * (1+spread n+K)^(n-1) := by
  rw [factor,norm_mul]
  refine mul_le_mul (D.weight_le hη i) ?_ (norm_nonneg _) (weightBound_pos _).le
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hη.le, div_le_iff₀
    (norm_pos_iff.mpr (show (pencil Y w).det ≠ 0 from det_ne_of_away hη hw))]
  exact D.compare_drop hp hK hw i

end Nodes

namespace Frame
variable (F : Frame B η)

def shifts (Y : Mat n) (r : ℝ) : Prop :=
  ∀ i, ‖slot B Y η (F.D.points i) - slot B B η (F.D.points i)‖ ≤ r

theorem slot_change (hη : 0 < η) (hK : 0 ≤ K) (hp : paired B Y (K*η)) {w : ℂ}
    (hw : away Y w η) (hs : F.shifts Y 1) :
    ‖slot Y Y η w * (F.S B)⁻¹‖ ≤
      n * ((weightBound n * (1+spread n+K)^(n-1)) * (matrixCost n + invCost n)) := by
  rw [F.D.new_slot hη Y w,Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin n) : ‖slot B Y η (F.D.points i) * (F.S B)⁻¹‖ ≤ matrixCost n + invCost n := by
    apply (norm_le_norm_sub_add _ (slot B B η (F.D.points i) * (F.S B)⁻¹)).trans
    rw [add_comm,← sub_mul]
    exact add_le_add (F.selected i) ((norm_mul_le _ _).trans ((mul_le_mul (hs i)
      (F.inverse_le hη) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have h2 := fun (i : Fin n) => mul_le_mul (F.D.factor_bound hη hK hp hw i)
    (h i) (norm_nonneg _) ((norm_nonneg _).trans (F.D.factor_bound hη hK hp hw i))
  simp only [smul_mul_assoc,norm_smul]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h2 i)).trans_eq (by simp)

theorem change_le (hη : 0 < η) (hK : 0 ≤ K) (hp : paired B Y (K*η))
    (hs : F.shifts Y 1) (G : Frame Y η) : ‖G.S Y * (F.S B)⁻¹‖ ≤ changeCost n K := by
  rw [S, Nodes.coords, stack_mul]
  have := matrixCost_pos n
  have := weightBound_pos n
  have := invCost_pos n
  have := spread_pos n
  exact stack_bound _ (by positivity) (fun i => F.slot_change hη hK hp (G.D.away i) hs)

end Frame
end Adapt
end Crossing
