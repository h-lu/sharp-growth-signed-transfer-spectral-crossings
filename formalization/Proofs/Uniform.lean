module

public import Proofs.Slot
public import Proofs.Energy

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

variable {X : Mat n} {δ : ℝ}

def Good (m : ℕ) (M ρ : ℝ) (B : Mat n) := ‖B‖ ≤ M ∧ diskCap m ρ B

/-- Two uniform constants supplied by the resolvent and adjugate estimates. -/
structure Bounds (n m : ℕ) (M ρ : ℝ) where
  C : ℝ
  L : ℝ
  one : 1 ≤ C
  pos : 0 < L
  res : ∀ B : Mat n, ‖B‖ ≤ M → diskCap m ρ B →
    ∀ η ∈ Ioc (0:ℝ) 1, ∀ w, away B w η → ‖resolvent B w‖ ≤ C / η^m
  slots : SlotsControlled n m M ρ L
  order : 1 ≤ m

theorem bounds_exist (n m : ℕ) [NeZero n] (M : ℝ) (hρ : 0 < ρ) (hm : 1 ≤ m) :
    Nonempty (Bounds n m M ρ) := by
  obtain ⟨C,hC,hres⟩ := resolvent_uniform n m M hρ
  obtain ⟨L,hL,hslots⟩ := slots_controlled n m M hm hρ
  exact ⟨⟨C,L,hC,hL,hres,hslots,hm⟩⟩

namespace Bounds
variable (W : Bounds n m M ρ)

def radius := min 1 (min W.L⁻¹ ((2 * invCost n * (matrixCost n * W.L))⁻¹))

theorem radius_pos : 0 < W.radius := by
  have := W.pos
  have := invCost_pos n
  have := matrixCost_pos n
  unfold radius
  positivity

theorem radius_le : W.radius ≤ 1 := min_le_left _ _

theorem radius_mul : W.L * W.radius ≤ 1 := by
  have hr : W.radius ≤ W.L⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  exact (mul_le_mul_of_nonneg_left hr W.pos.le).trans_eq (mul_inv_cancel₀ W.pos.ne')

theorem radius_small : invCost n * (matrixCost n * (W.L * W.radius)) ≤ 1/2 := by
  have := W.pos
  have := invCost_pos n
  have := matrixCost_pos n
  have hr : W.radius ≤ (2 * invCost n * (matrixCost n * W.L))⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc
    _ ≤ invCost n * (matrixCost n * (W.L * (2 * invCost n * (matrixCost n * W.L))⁻¹)) := by
      gcongr
    _ = 1/2 := by field_simp

def maxSize := matrixCost n * W.C
theorem size_pos : 0 < W.maxSize := mul_pos (matrixCost_pos _) (zero_lt_one.trans_le W.one)

theorem frame_bound (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η) :
    ‖F.S B‖ ≤ W.maxSize/η^(m-1) := by
  rw [maxSize,mul_div_assoc]
  exact F.norm_le hη (W.res B hB.1 hB.2 _ hη) W.order (zero_le_one.trans W.one)

def Close (B Y : Mat n) (η : ℝ) := ‖Y-B‖ ≤ W.radius*η^(m-1)

theorem close_norm (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (hy : W.Close B Y η) :
    ‖Y‖ ≤ M+1 := by
  apply (norm_le_norm_sub_add Y B).trans
  rw [add_comm M]
  exact add_le_add (le_trans hy ((mul_le_of_le_one_right W.radius_pos.le
    (pow_le_one₀ hη.1.le hη.2)).trans W.radius_le)) hB.1

theorem slot_small (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hy : W.Close B Y η) : F.shifts Y (W.L * W.radius) := by
  have hp := hη.1
  intro i
  apply (W.slots B hB.1 hB.2 η hη F.D i Y B (W.close_norm hB hη hy)
    (hB.1.trans (le_add_of_nonneg_right zero_le_one))).trans
  have := W.pos
  apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ W.L/η^(m-1))).trans_eq
  field_simp

theorem frame_small (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hy : W.Close B Y η) : ‖F.S Y - F.S B‖ ≤ matrixCost n * (W.L * W.radius) := by
  rw [Frame.S,Frame.S,Nodes.coords,Nodes.coords,stack_sub]
  exact stack_bound _ (mul_nonneg W.pos.le W.radius_pos.le) (W.slot_small hB hη F hy)

theorem inverse_bound (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hy : W.Close B Y η) : (F.S Y).det ≠ 0 ∧ ‖(F.S Y)⁻¹‖ ≤ 2*invCost n :=
  stable_inverse F.det_ne (F.inverse_le hη.1) ((mul_le_mul_of_nonneg_left
    (W.frame_small hB hη F hy) (invCost_pos n).le).trans W.radius_small)

theorem change_bound (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hK : 0 ≤ K) (hp : paired B Y (K*η)) (hy : W.Close B Y η)
    (F : Frame B η) (G : Frame Y η) :
    ‖G.S Y * (F.S B)⁻¹‖ ≤ changeCost n K :=
  F.change_le hη.1 hK hp (fun i => (W.slot_small hB hη F hy i).trans W.radius_mul) G


/-- No smallness is needed here beyond the size of the frozen defect. -/
def defect := matrixCost n * invCost n + W.maxSize * invCost n

theorem defect_pos : 0 < W.defect :=
  add_pos (mul_pos (matrixCost_pos _) (invCost_pos _)) (mul_pos W.size_pos (invCost_pos _))

theorem approx_fixed (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hy : ‖Y-B‖ ≤ η^m) :
    ‖F.S B * Y * (F.S B)⁻¹ - F.Z‖ ≤ W.defect * η := by
  have hp := hη.1
  have h₁ := F.inverse_le hp
  have h₂ := W.frame_bound hB hη F
  have h₃ := (similar_close F.det_ne B F.Z).trans (mul_le_mul (F.generator_base hp) h₁
    (norm_nonneg _) ((norm_nonneg _).trans (F.generator_base hp)))
  have h₄ : ‖F.S B * (Y-B) * (F.S B)⁻¹‖ ≤ W.maxSize * invCost n * η := by
    apply (norm_mul_le _ _).trans
    have hi := (norm_mul_le _ _).trans (mul_le_mul h₂ hy (norm_nonneg _) ((norm_nonneg _).trans h₂))
    apply (mul_le_mul hi h₁ (norm_nonneg _) ((norm_nonneg _).trans hi)).trans_eq
    rw [show η^m = η^(m-1) * η by rw [← pow_succ,Nat.sub_add_cancel W.order]]
    field_simp
  rw [defect,add_mul,add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F.S B * B * (F.S B)⁻¹) _).trans
  rw [← sub_mul,← mul_sub]
  exact add_le_add h₄ (h₃.trans_eq (mul_right_comm _ _ _))

theorem paired_fixed (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hy : ‖Y-B‖ ≤ η^m) : paired F.Z Y (matchFactor n * W.defect * η) := by
  rw [mul_assoc]
  exact similarity_pair (mul_pos W.defect_pos hη.1) F.det_ne (W.approx_fixed hB hη F hy)

theorem matched (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hy : ‖Y-B‖ ≤ η^m) : paired B Y ((2 * (matchFactor n * W.defect)) * η) := by
  have h := (W.paired_fixed hB hη F hy)
  have h' := W.paired_fixed (Y := B) hB hη F (by
    rw [sub_self,norm_zero]
    exact pow_nonneg hη.1.le _)
  rw [two_mul,add_mul]
  exact h'.symm.trans h

end Bounds
end Adapt
end Crossing
