module

public import Proofs.OptimalChoice
public import Proofs.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

theorem pieces.integrable (hq : pieces P p Q a b) : IntervalIntegrable Q volume a b := by
  suffices h : ∀ k ≤ P.cells, IntervalIntegrable Q volume (P.cut 0) (P.cut k) by
    simpa only [hq.1.1,hq.1.2.1] using h _ le_rfl
  intro k hk
  induction k with
  | zero => exact IntervalIntegrable.refl
  | succ k ih =>
    apply (ih (Nat.le_of_succ_le hk)).trans
    choose q _ he using hq.2 k hk
    let f : Path n := fun x => Matrix.of (fun i j => (q i j).eval (x:ℂ))
    have hc : Continuous f := continuous_matrix fun i j =>
      (q i j).continuous.comp Complex.continuous_ofReal
    have h := (hq.1.2.2 k hk).le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).mp
      (hc.intervalIntegrable _ _)).congr_fun (fun x hx => Matrix.ext fun i j =>
        (he i j x hx).symm) measurableSet_Ioo

theorem Mesh.onInterval.strict (hp : P.onInterval a b) :
    StrictMonoOn P.cut (Icc 0 P.cells) := by
  apply strictMonoOn_of_lt_succ ordConnected_Icc
  exact fun i _ _ hi => hp.2.2 i hi.2

namespace Algebraic

def framed (H : ℝ) (j : ℕ) (Z : Mat n) : Prop :=
  ∃ U V : Mat n, frame H U V ∧ Dissipates j (U*Z*V) (sigma j Z)

theorem diagonal_framed [NeZero n] (hH : 1 ≤ H) {U : Mat n} {d : Fin n → ℂ}
    (hu : U.det ≠ 0) (hb : ‖U‖ * ‖U⁻¹‖ ≤ H) (he : Z = U * diagonal d * U⁻¹) :
    framed H j Z := by
  have hi := nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu)
  have hn : 0 < ‖U‖ := norm_pos_iff.mpr (by rintro rfl; simp at hi)
  have hs : sigma j Z = sigma j (diagonal d) := by
    rw [he,sigma,parts,roots,charpoly_mul_comm,← mul_assoc,hi,one_mul]
    rfl
  refine ⟨‖U‖ • U⁻¹,‖U‖⁻¹ • U,⟨box_of_norm ?_,box_of_norm ?_,?_⟩,?_⟩
  · rwa [norm_smul,Real.norm_of_nonneg hn.le]
  · rwa [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖U‖⁻¹),inv_mul_cancel₀ hn.ne']
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hn.ne',one_smul,hi]
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hn.ne',
    one_smul,hs,he,← mul_assoc,← mul_assoc,hi,one_mul,mul_assoc,hi,mul_one]
  exact dissipates_diagonal j d

def frameCost (n : ℕ) (H : ℝ) := matrixCost n*(H+H)

theorem frameCost_one (n : ℕ) (hH : 1 ≤ H) : 1 ≤ frameCost n H :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)

theorem optimal.bounds (h : optimal H j Z X) (hH : 0 ≤ H) :
    X.det ≠ 0 ∧ ‖X⁻¹‖ ≤ frameCost n H ∧ ‖X‖ ≤ frameCost n H := by
  obtain ⟨T,⟨hx,ht,he⟩,_⟩ := h
  rw [inv_eq_right_inv he]
  exact ⟨det_ne_zero_of_right_inverse he,ht.bound hH,hx.bound hH⟩

theorem frame.dist {U V : Mat n} (hf : frame H U V) (hH : 0 ≤ H) (hd : ‖X-Z‖ ≤ h) :
    ‖U*X*V - U*Z*V‖ ≤ frameCost n H * h * frameCost n H := by
  rw [← sub_mul,← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (hf.1.bound hH) hd (norm_nonneg _)
      ((norm_nonneg U).trans (hf.1.bound hH)))) (hf.2.1.bound hH) (norm_nonneg _)
        (by have := matrixCost_pos n; have := (norm_nonneg _).trans hd; unfold frameCost; positivity))

end Algebraic
end Crossing
