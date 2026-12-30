module

public import Proofs.Perron

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Perron
open Matrix
variable {r : ℕ} {P : RMat r} {v w : Fin r → ℝ} {μ : ℝ}

theorem cycle.pow_mono (h : cycle P) (k : ℕ) (hle : v ≤ w) :
    P^k *ᵥ v ≤ P^k *ᵥ w := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,← mulVec_mulVec]
    exact h.mono ih

theorem pow_eigen (he : P *ᵥ v = μ • v) (k : ℕ) :
    P^k *ᵥ v = μ^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,he,smul_smul,pow_succ]

variable [NeZero r]

def first (r : ℕ) [NeZero r] : Fin r → ℝ := Pi.single 0 1

theorem first_nonneg : 0 ≤ first r := by
  intro i
  simp [first,Pi.single_apply]
  split <;> norm_num

@[simp] theorem first_zero : first r 0 = 1 := by simp [first]

theorem first_le (hv : ∀ i, 0 < v i) : first r ≤ (v 0)⁻¹ • v := by
  intro i
  by_cases hi : i = 0
  · simp [hi,(hv 0).ne']
  · simpa [first,Pi.single_apply,hi] using mul_nonneg (inv_nonneg.mpr (hv 0).le) (hv i).le

theorem cycle.first_order (h : cycle P) (n : ℕ) : first r ≤ P^n *ᵥ first r := by
  simpa using h.powers first_nonneg (Nat.zero_le n)

theorem cycle.first_lower (h : cycle P) (hv : ∀ i, 0 < v i) (hμ : 1 ≤ μ)
    (he : P *ᵥ v = μ • v) :
    ∃ c > (0:ℝ), ∀ k : ℕ, c * μ^k ≤ (P^k *ᵥ first r) 0 := by
  have hm : 0 < μ := by linarith
  have hx := h.pos first_nonneg (fun eq => one_ne_zero (first_zero.symm.trans (congrFun eq 0)))
  let f := fun i => (P^r *ᵥ first r) i / v i
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hf : 0 < f j := div_pos (hx j) (hv j)
  have h0 := hv 0
  have hle : f j • v ≤ P^r *ᵥ first r := fun i =>
    (le_div_iff₀ (hv i)).mp (hj i (Finset.mem_univ _))
  refine ⟨min 1 (f j * v 0) / μ^r,by positivity,?_⟩
  intro k
  by_cases hk : k ≤ r
  · refine le_trans ?_ (h.first_order k 0)
    rw [first_zero,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans
      (pow_le_pow_right₀ hμ hk)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
  have hl := h.pow_mono n hle 0
  rw [mulVec_smul,pow_eigen he,mulVec_mulVec,← pow_add,add_comm n r,Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul,smul_eq_mul] at hl
  refine le_trans ?_ hl
  rw [pow_add,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
    (by ring)

theorem cycle.first_upper (h : cycle P) (hv : ∀ i, 0 < v i)
    (he : P *ᵥ v = μ • v) (k : ℕ) :
    P^k *ᵥ first r ≤ μ^k • ((v 0)⁻¹ • v) := by
  have ht := h.pow_mono k (first_le hv)
  rwa [mulVec_smul,pow_eigen he,smul_comm] at ht

end Perron
end Crossing
