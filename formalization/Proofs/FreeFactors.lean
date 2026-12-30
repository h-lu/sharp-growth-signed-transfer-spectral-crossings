module

public import Proofs.NeutralExp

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

theorem Groups.exp_dilate (G : Groups n) (f : ℕ → ℝ) (s : ℝ) :
    NormedSpace.exp (s • G.dilate f) = G.dilate (fun i => exp (s * f i)) := by
  rw [dilate,← diagonal_smul,Matrix.exp_diagonal,dilate]
  congr 1
  funext t
  let D := fun k => (f (G.group k) : ℂ)
  have hu : NormedSpace.exp (s • D) t = NormedSpace.exp ((s • D) t) :=
    NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) t) (continuous_apply _) _
  rw [hu,Pi.smul_apply,Complex.real_smul,← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,
    Complex.ofReal_mul]

theorem skew_rotations {Y : Mat n} (h : Yᴴ = -Y) (s : ℝ) :
    NormedSpace.exp (s • Y) ∈ unitary (Mat n) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change (s • Y)ᴴ = -(s • Y)
  rw [conjTranspose_smul,star_trivial,h,smul_neg]

namespace Passage

def rotation (P : Passage n k) (s : ℝ) := NormedSpace.exp (s • P.Ω)
def scalarFlow (P : Passage n k) (s : ℝ) := P.G.dilate (fun i => exp (s * P.γ i))

theorem rotation_cancel (P : Passage n k) (s : ℝ) : P.rotation s * P.rotation (-s) = 1 := by
  rw [rotation,rotation,← matrix_exp_add,add_neg_cancel,zero_smul,NormedSpace.exp_zero]

theorem rotation_det (P : Passage n k) (s : ℝ) : (P.rotation s).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (P.rotation_cancel s)

theorem rotation_inv (P : Passage n k) (s : ℝ) : (P.rotation s)⁻¹ = P.rotation (-s) :=
  Matrix.inv_eq_right_inv (P.rotation_cancel s)

theorem rotation_real (P : Passage n k) (s : ℝ) : realMat (P.rotation s) := by
  apply matrix_exp_real
  intro i j
  simp [Ω,cx,diagonal_apply]
  split <;> simp

theorem skew.unitary (h : P.skew) (s : ℝ) : P.rotation s ∈ _root_.unitary (Mat n) :=
  skew_rotations h s

namespace bounded
variable (h : P.bounded M g)
include h

theorem diagRot (s : ℝ) : P.G.diag (P.rotation s) = P.rotation s := by
  rw [rotation,matrix_exp_flow]
  exact Groups.diag_U continuousOn_const (fun _ _ => h.diagΩ)
    (a := min s 0) (b := max s 0) ⟨min_le_right ..,le_max_right ..⟩
    ⟨min_le_left ..,le_max_left ..⟩ _

theorem commute (s t : ℝ) : P.scalarFlow s * P.rotation t = P.rotation t * P.scalarFlow s :=
  Groups.dilate_comm (h.diagRot t) _

theorem factor (s : ℝ) : P.free s = P.scalarFlow s * P.rotation s := by
  have hc : Commute (P.G.dilate P.γ) P.Ω := Groups.dilate_comm h.diagΩ _
  rw [free,show cx P.D = P.G.dilate P.γ + P.Ω from (add_sub_cancel ..).symm,smul_add,
    Matrix.exp_add_of_commute _ _ ((hc.smul_left s).smul_right s),Groups.exp_dilate]
  rfl

theorem scaled_neutral (a : ℝ) : sigma 1 (a • P.Ω) = 0 := by
  obtain ⟨w,hw⟩ := labels_exists P.Ω
  have he (i : Fin n) : (a • w i).re = 0 := by
    rw [Complex.real_smul,Complex.re_ofReal_mul,h.neutral (hw.mem i),mul_zero]
  rw [(hw.scale_real a).sigma_eq (fun i j _ => (he j).trans_le (he i).symm.le) h.groups.dim_pos]
  exact Finset.sum_eq_zero fun i _ => he _

end bounded
end Passage
end Crossing
