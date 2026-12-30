module

public import Proofs.MaxRows

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

def Nodes.coords (D : Nodes B η) (p : Pick n) (Y : Mat n) :=
  stack (fun i => slot B Y η (D.points i)) p

structure Frame (B : Mat n) (η : ℝ) where
  D : Nodes B η
  p : Pick n
  valid : (D.coords p B).det ≠ 0
  selected : ∀ i, ‖slot B B η (D.points i) * (D.coords p B)⁻¹‖ ≤ matrixCost n

theorem frame_exists [NeZero n] (B : Mat n) (hη : 0 < η) : Nonempty (Frame B η) := by
  obtain ⟨D⟩ := nodes_exist B hη
  have h : ∀ i, (slot B B η (D.points i)).det ≠ 0 := by
    intro i
    rw [slot_self,resolvent, ← Complex.coe_smul, Matrix.det_smul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hη.ne')) (inv_ne_zero (D.det_ne hη i))
  obtain ⟨p,hp,hq⟩ := pick_exists (fun i => slot B B η (D.points i)) h
  exact ⟨⟨D,p,hp,hq⟩⟩

def invCost (n : ℕ) : ℝ := 1 + n * (weightBound n * matrixCost n)
theorem invCost_one (n : ℕ) : 1 ≤ invCost n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos (weightBound_pos _)
    (matrixCost_pos _)).le)

theorem invCost_pos (n : ℕ) : 0 < invCost n := zero_lt_one.trans_le (invCost_one _)

namespace Frame
variable (F : Frame B η)

def S (Y : Mat n) := F.D.coords F.p Y
def d (i : Fin n) := F.D.points (F.p i).1
def Z := Matrix.diagonal F.d

theorem det_ne : (F.S B).det ≠ 0 := F.valid

theorem inverse_le (hη : 0 < η) : ‖(F.S B)⁻¹‖ ≤ invCost n := by
  have h := congrArg (fun M => M * (F.S B)⁻¹) (F.D.reconstruct hη)
  simp only [one_mul, Finset.sum_mul, smul_mul_assoc] at h
  calc
    _ = ‖∑ i, F.D.weight i • (slot B B η (F.D.points i) * (F.S B)⁻¹)‖ := congrArg norm h
    _ ≤ ∑ _ : Fin n, weightBound n * matrixCost n :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (by
        intro i _
        rw [norm_smul]
        exact mul_le_mul (F.D.weight_le hη i) (F.selected i) (norm_nonneg _) (weightBound_pos _).le))
    _ ≤ _ := by simp [invCost]

theorem norm_le (hη : η ∈ Ioc (0:ℝ) 1)
    (hres : ∀ w, away B w η → ‖resolvent B w‖ ≤ K/η^m) (hm : 1 ≤ m) (hk : 0 ≤ K) :
    ‖F.S B‖ ≤ matrixCost n * (K / η^(m-1)) := by
  have hp := hη.1
  apply stack_bound F.p (by positivity)
  intro i
  rw [slot_self,norm_smul, Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (hres _ (F.D.away i)) hp.le).trans_eq
  rw [show η^m = η^(m-1) * η by rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp

theorem generator (Y : Mat n) (i j : Fin n) :
    (F.Z * F.S Y - F.S Y * Y) i j =
      (((η:ℂ)/(pencil B (F.d i)).det)*(pencil Y (F.d i)).det) * (1 : Mat n) (F.p i).2 j := by
  rw [Z, Matrix.sub_apply, Matrix.diagonal_mul]
  exact congrArg (fun M => M (F.p i).2 j) (slot_generator B Y η (F.d i))

theorem generator_le (hη : 0 < η) (hk : 0 ≤ K)
    (hh : ∀ i, ‖(pencil Y (F.D.points i)).det‖ ≤ K * ‖(pencil B (F.D.points i)).det‖) :
    ‖F.Z * F.S Y - F.S Y * Y‖ ≤ matrixCost n * (η*K) := by
  apply norm_of_entries (by positivity)
  intro i j
  rw [F.generator,norm_mul,norm_mul,norm_div,Complex.norm_of_nonneg hη.le]
  have h1 : ‖(1 : Mat n) (F.p i).2 j‖ ≤ 1 := by
    by_cases he : (F.p i).2 = j
    · subst j; rw [Matrix.one_apply_eq,norm_one]
    · rw [Matrix.one_apply_ne he,norm_zero]; exact zero_le_one
  apply (mul_le_of_le_one_right (by positivity) h1).trans
  have hd : 0 < ‖(pencil B (F.d i)).det‖ := norm_pos_iff.mpr (F.D.det_ne hη (F.p i).1)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh _) hη.le

theorem generator_base (hη : 0 < η) :
    ‖F.Z * F.S B - F.S B * B‖ ≤ matrixCost n * η := by
  simpa only [mul_one] using F.generator_le (Y := B) hη zero_le_one (by simp)

end Frame
end Adapt
end Crossing
