module

public import Proofs.BalancedVolume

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

variable {X Y B : Mat n} {v : Vec n}

def boundedLeft (X Y : Mat n) (C : ℝ) :=
  ∃ A : Mat n, X = A * Y ∧ A.det ≠ 0 ∧ ‖A‖ ≤ exp C ∧ ‖A⁻¹‖ ≤ exp C

theorem le_exp_above (x : ℝ) : x ≤ exp x := (le_add_of_nonneg_right one_pos.le).trans (add_one_le_exp x)

theorem boundedLeft.intro (hd : B.det ≠ 0) (h₁ : ‖B‖ ≤ C) (h₂ : ‖B⁻¹‖ ≤ C) (Y : Mat n) :
    boundedLeft (B*Y) Y C :=
  ⟨B,rfl,hd,h₁.trans (le_exp_above _),h₂.trans (le_exp_above _)⟩

theorem boundedLeft.mono (h : boundedLeft X Y C) (hle : C ≤ K) : boundedLeft X Y K := by
  obtain ⟨A,ha,hd,hb,hc⟩ := h
  exact ⟨A,ha,hd,hb.trans (exp_le_exp.mpr hle),hc.trans (exp_le_exp.mpr hle)⟩

theorem boundedLeft.trans (h : boundedLeft X Y C) (h' : boundedLeft Y Z K) :
    boundedLeft X Z (C+K) := by
  obtain ⟨A,rfl,hd,h₁,h₂⟩ := h
  obtain ⟨B,rfl,hb,h₃,h₄⟩ := h'
  refine ⟨A*B,(Matrix.mul_assoc ..).symm,det_prod hd hb,?_,?_⟩
  · rw [exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul h₁ h₃ (norm_nonneg _) (exp_pos _).le)
  rw [Matrix.mul_inv_rev,exp_add,mul_comm]
  exact (norm_mul_le ..).trans (mul_le_mul h₄ h₂ (norm_nonneg _) (exp_pos _).le)

theorem boundedLeft.symm (h : boundedLeft X Y C) : boundedLeft Y X C := by
  obtain ⟨A,rfl,hd,hb,hc⟩ := h
  exact ⟨A⁻¹,(Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)).symm,
    det_inv hd,hc,by rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)];exact hb⟩

theorem boundedLeft.action_le (h : boundedLeft X Y C) (v : Vec n) :
    ‖act X v‖ ≤ ‖act Y v‖ * exp C := by
  obtain ⟨A,rfl,hd,hb,hc⟩ := h
  rw [act_mul,mul_comm]
  exact (norm_act_le ..).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem boundedLeft.log_action (h : boundedLeft X Y C) (hd : Y.det ≠ 0) (hv : v ≠ 0) :
    |log ‖act X v‖ - log ‖act Y v‖| ≤ C := by
  have hx : X.det ≠ 0 := by obtain ⟨A,rfl,ha,_⟩ := h;exact det_prod ha hd
  exact log_exp_ratio (norm_pos_iff.mpr (Spectral.act_nonzero hx hv))
    (norm_pos_iff.mpr (Spectral.act_nonzero hd hv)) (h.action_le v) (h.symm.action_le v)

theorem boundedLeft.volume_le (h : boundedLeft X Y C) (hk : k ≤ n) :
    vol k X ≤ vol k Y * exp (k*C) := by
  obtain ⟨A,rfl,hd,hb,hc⟩ := h
  rw [exp_nat_mul,mul_comm]
  exact (vol_mul_le ..).trans (mul_le_mul_of_nonneg_right ((vol_le_pow _ hk).trans
    (pow_le_pow_left₀ (norm_nonneg _) hb _)) (norm_nonneg _))

theorem boundedLeft.log_volume (h : boundedLeft X Y C) (hd : Y.det ≠ 0) (hk : k ≤ n) :
    |log (vol k X) - log (vol k Y)| ≤ k*C := by
  have hx : X.det ≠ 0 := by obtain ⟨A,rfl,ha,_⟩ := h;exact det_prod ha hd
  exact log_exp_ratio (vol_pos hx hk) (vol_pos hd hk) (h.volume_le hk) (h.symm.volume_le hk)

theorem twoSided.boundedLeft [NeZero n] (h : twoSided (X*Y⁻¹) C)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : boundedLeft X Y (1+C) := by
  have hm (A : Mat n) (ha : ‖A-1‖ ≤ C) : ‖A‖ ≤ exp (1+C) :=
    (norm_le_norm_sub_add A 1).trans ((by rw [norm_one,add_comm];gcongr :
      ‖A-1‖ + ‖(1:Mat n)‖ ≤ 1+C).trans (le_exp_above _))
  exact ⟨X*Y⁻¹,(Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hy)).symm,
    det_prod hx (det_inv hy),hm _ h.1,hm _ h.2⟩

end Crossing

