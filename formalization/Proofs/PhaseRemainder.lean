module

public import Proofs.PhaseDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

namespace Terminal

def Jmix (T : Terminal n) (t : ℝ) := T.G.diag (T.D t + T.D t * T.K t)
def defect (T : Terminal n) (t : ℝ) := T.G.diag (T.D t * T.K t) +
  T.ε • (T.mixVelocity t + T.Jmix t * T.mix t - T.mix t * T.diagonalD t)

theorem defect_diag (T : Terminal n) (t : ℝ) : T.G.diag (T.defect t) = T.defect t := by
  have hd : T.G.diag (T.diagonalD t) = T.diagonalD t :=
    Groups.diag_iff.mpr fun _ _ h => Matrix.diagonal_apply_ne _ (fun e => h (congrArg _ e))
  have hj : T.G.diag (T.Jmix t) = T.Jmix t := Groups.diag_diag ..
  rw [defect,Groups.diag_add,Groups.diag_diag,Groups.diag_smul,Groups.diag_sub,
    Groups.diag_add,T.mixV_diag,Groups.diag_mul hj (T.mix_diag t),Groups.diag_mul (T.mix_diag t) hd]

namespace data
variable (h : T.data M L g F H₀)
include h

theorem Jmix_bound (he : positiveTime T.ε) (ht : t ∈ Icc T.c T.b) :
    ‖T.Jmix t‖ ≤ errCost n F H₀ := by
  have hu := h.errorBound he ht
  change ‖-T.ε • T.Jmix t‖ ≤ _ at hu
  rw [norm_smul,norm_neg,Real.norm_of_nonneg he.1.le,mul_comm] at hu
  exact le_of_mul_le_mul_right hu he.1

theorem diagD_bound (ht : t ∈ Icc T.c T.b) : ‖T.diagonalD t‖ ≤ F*F := by
  rw [diagonalD,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (mul_self_nonneg F)).mpr fun i =>
    (entry_le _ i i).trans (h.frame.normD ht)

def defectCost (n : ℕ) (M F H δ : ℝ) :=
  let k := mixCost n M F δ
  matrixCost n * (F*F * |H|) + (k + errCost n F H * k + k * (F*F))

omit h in
theorem defect_nn (n : ℕ) (M F H : ℝ) (hd : 0 < δ) : 0 ≤ defectCost n M F H δ := by
  have := matrixCost_pos n
  have := mul_self_nonneg F
  have := mixCost_nn n M F hd
  have := errCost_pos n F H
  unfold defectCost
  positivity

theorem defect_bound (he : positiveTime T.ε) (ht : t ∈ Icc T.c T.b)
    (hs : simplePairs T.G T.A T.c T.b M₂ δ) (hp : eigenFrame T.G T.A T.P T.c T.b F) :
    ‖T.defect t‖ ≤ defectCost n M F H₀ δ * T.ε := by
  have hf := mul_self_nonneg F
  have hk := mixCost_nn n M F hs.1
  have hb := h.mix_bound hs hp ht
  have hm := (h.Kbound ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) he.1.le)
  rw [defect,defectCost]
  rw [add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · refine (T.G.diag_le _).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul (h.frame.normD ht) hm (norm_nonneg _) hf)) (matrixCost_pos _).le
  rw [norm_smul,Real.norm_of_nonneg he.1.le,mul_comm]
  apply mul_le_mul_of_nonneg_right _ he.1.le
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add hb.2 ((norm_mul_le ..).trans (mul_le_mul
      (h.Jmix_bound he ht) hb.1 (norm_nonneg _) (errCost_pos ..)))))
    ((norm_mul_le ..).trans (mul_le_mul hb.1 (h.diagD_bound ht) (norm_nonneg _) hk)))


theorem defect_eq (he : 0 < T.ε) (ht : t ∈ Icc T.c T.b)
    (hs : simplePairs T.G T.A T.c T.b M₂ δ) (hp : eigenFrame T.G T.A T.P T.c T.b F) :
    -(T.ε⁻¹ • ((T.Λ + T.errorPath) t * (1+T.ε • T.mix t))) +
      T.ε • T.mixVelocity t + (1 + T.ε • T.mix t) * (T.ε⁻¹ • T.Λ t - T.diagonalD t) =
    T.defect t := by
  have hJ : T.Jmix t = (T.Λ t * T.mix t - T.mix t * T.Λ t) + T.diagonalD t +
      T.G.diag (T.D t * T.K t) := by
    rw [h.mix_commutator hs hp ht,sub_add_cancel,Jmix,Groups.diag_add]
  change -(T.ε⁻¹ • ((T.Λ t + -T.ε • T.Jmix t) * _)) + _ + _ = _
  simp only [defect,add_mul,mul_add,mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,neg_smul,smul_neg,smul_add,smul_sub,
    inv_smul_smul₀ he.ne',neg_mul]
  rw [hJ]
  abel

end data
end Terminal
end Crossing

