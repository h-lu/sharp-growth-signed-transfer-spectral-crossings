module

public import Proofs.Motion

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Moving
open Real Adapt Cluster Propagation
variable {n m j i : ℕ} {M L ρ s ε d R η K C a b x t : ℝ}
  {A E Y : Path n} {P : Mesh} {ζ : ℂ} {B X V U D : Mat n}
variable (W : Bounds n m M ρ) (T : Tests n m M ρ)

def pairing (n : ℕ) (C : ℝ) := 2*(matchFactor n * defect n C)
def change (n : ℕ) (C : ℝ) := 2 * changeCost n (pairing n C)
def jump (n : ℕ) (C : ℝ) := (n:ℝ) * (change n C + change n C)

theorem pairing_nonneg (n : ℕ) (hC : 0 < C) : 0 ≤ pairing n C :=
  mul_nonneg (by norm_num) (mul_nonneg (matchFactor_nonneg _) (defect_pos _ hC).le)

theorem change_nonneg (n : ℕ) (hC : 0 < C) : 0 ≤ change n C :=
  mul_nonneg (by norm_num) (changeCost_nonneg _ (pairing_nonneg _ hC))

theorem jump_nonneg (n : ℕ) (hC : 0 < C) : 0 ≤ jump n C :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (change_nonneg _ hC) (change_nonneg _ hC))

theorem matched (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B X η) (hp : Compare B X M η C) (hC : 1 ≤ C) (F : Frame B η) :
    paired B X (pairing n C * η) := by
  have hc' : W.Close B B η := by
    rw [Bounds.Close,sub_self,norm_zero]
    exact mul_nonneg W.radius_pos.le (pow_nonneg hη.1.le _)
  have hp' : Compare B B M η C := fun _ _ _ => le_mul_of_one_le_left (norm_nonneg _) hC
  have h := zero_lt_one.trans_le hC
  rw [pairing,two_mul,add_mul]
  exact (pair W hB hη hc' hp' h F).symm.trans (pair W hB hη hc hp h F)

theorem norm_one_change [NeZero n] (hi : V.det ≠ 0)
    (hh : ‖X-V‖ * ‖V⁻¹‖ ≤ 1) : ‖X * V⁻¹‖ ≤ 2 := by
  have h := (norm_mul_le _ _).trans hh
  rw [sub_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi)] at h
  exact (norm_le_norm_sub_add _ (1 : Mat n)).trans ((add_le_add h norm_one.le).trans_eq (by norm_num))

theorem near_change [NeZero n] (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B V η) (F : Frame B η) :
    ‖F.S B * (F.S V)⁻¹‖ ≤ 2 ∧ ‖F.S V * (F.S B)⁻¹‖ ≤ 2 := by
  obtain ⟨hi,hi'⟩ := W.inverse_bound hB hη F hc
  have h := (mul_le_mul_of_nonneg_left (W.frame_small hB hη F hc)
    (invCost_pos n).le).trans W.radius_small
  constructor
  · apply norm_one_change hi
    rw [norm_sub_rev,mul_comm]
    exact (mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans (by linarith)
  · apply norm_one_change F.det_ne
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (F.inverse_le hη.1) (norm_nonneg _)).trans (by linarith)

theorem via (S : Mat n) (hi : S.det ≠ 0) {K' : ℝ}
    (h : ‖U * S⁻¹‖ ≤ K) (h' : ‖S * V⁻¹‖ ≤ K') :
    ‖U*V⁻¹‖ ≤ exp (K*K') := by
  have hh := (norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))
  rw [← mul_assoc,mul_assoc U S⁻¹,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),mul_one] at hh
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem switch [NeZero n] (hB : Good m M ρ B) (hX : Good m M ρ X)
    (hη : η ∈ Ioc (0:ℝ) 1)
    (hx : W.Close B X η) (hpx : Compare B X M η C) (hc : W.Close B V η) (hC : 1 ≤ C)
    (F : Frame B η) (G : Frame X η) :
    ‖G.S X * (F.S V)⁻¹‖ ≤ exp (change n C) ∧
    ‖F.S V * (G.S X)⁻¹‖ ≤ exp (change n C) := by
  have hp := matched W hB hη hx hpx hC F
  have hx' : W.Close X B η := by rw [Bounds.Close,norm_sub_rev]; exact hx
  have hK := pairing_nonneg n (zero_lt_one.trans_le hC)
  obtain ⟨h₁,h₂⟩ := near_change W hB hη hc F
  constructor
  · rw [change,mul_comm]
    exact via _ F.det_ne (W.change_bound hB hη hK hp hx F G) h₁
  · exact via _ F.det_ne h₂ (W.change_bound hX hη hK hp.symm hx' G F)

end Moving
end Crossing
