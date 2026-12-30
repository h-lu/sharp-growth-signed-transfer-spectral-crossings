module

public import Proofs.Perron
public import Proofs.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem root_vec {r : ℕ} {B : Mat r} {z : ℂ} : z ∈ roots B ↔
    ∃ y : Fin r → ℂ, y ≠ 0 ∧ B *ᵥ y = z • y := by
  rw [mem_roots_iff,← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    exact ⟨v,hv.2,hv.apply_eq_smul⟩
  · rintro ⟨v,hv,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩

namespace Perron
open Matrix
variable {r : ℕ} {P : RMat r} {v w : Fin r → ℝ} {μ : ℝ}

theorem nn_entries (h : ∀ v : Fin r → ℝ, 0 ≤ v → v ≤ P *ᵥ v) (i j : Fin r) :
    0 ≤ P i j := by
  have hv : (0 : Fin r → ℝ) ≤ Pi.single j 1 := by
    intro k
    simp [Pi.single_apply]
    split <;> norm_num
  have ht := hv.trans (h _ hv)
  rw [mulVec_single_one] at ht
  exact ht i

theorem spectral_max [NeZero r] (h : ∀ i j, 0 ≤ P i j)
    (hv : ∀ i, 0 < v i) (hμ : 0 ≤ μ) (he : P *ᵥ v = μ • v) :
    sSup {t : ℝ | ∃ z ∈ roots (cx P), t = ‖z‖} = μ := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨μ,root_vec.mpr ⟨fun i => (v i : ℂ),?_,?_⟩,by simp [abs_of_nonneg hμ]⟩
    · intro hz
      exact (Complex.ofReal_ne_zero.mpr (hv 0).ne') (congrFun hz 0)
    · ext i : 1
      change (∑ j, (P i j : ℂ) * (v j : ℂ)) = μ * (v i : ℂ)
      exact_mod_cast (show ∑ j, P i j * v j = μ * v i from congrFun he i)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,hey⟩ := root_vec.mp hz
    let f := fun i => ‖y i‖ / v i
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hm (j) : ‖y j‖ ≤ f i * v j :=
      (div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ _))
    have hpos : 0 < ‖y i‖ := by
      by_contra! h0
      have hf : f i ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (hv i).le
      exact hy (funext fun j => norm_le_zero_iff.mp ((hm j).trans
        (mul_nonpos_of_nonpos_of_nonneg hf (hv j).le)))
    apply le_of_mul_le_mul_right _ hpos
    calc
      ‖z‖ * ‖y i‖ = ‖(cx P *ᵥ y) i‖ := by rw [hey]; simp
      _ ≤ ∑ j, ‖(P i j : ℂ) * y j‖ := norm_sum_le Finset.univ (fun j => (P i j : ℂ) * y j)
      _ ≤ ∑ j, f i * (P i j * v j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h i j),mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hm j) (h i j)
      _ = f i * (P *ᵥ v) i := (Finset.mul_sum _ _ _).symm
      _ = μ * ‖y i‖ := by
        rw [he, Pi.smul_apply,smul_eq_mul,mul_left_comm]
        rw [show f i * v i = ‖y i‖ from div_mul_cancel₀ _ (hv i).ne']

end Perron
end Crossing
