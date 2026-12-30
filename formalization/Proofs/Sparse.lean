module

public import Proofs.Eigenframe

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Simple
open Adapt Propagation
variable {n : ℕ} {M ρ K d : ℝ} {A B S T : Mat n}

theorem disk_unique {u : Fin n → ℂ} (hu : labels A u) (ha : diskCap 1 ρ A) (z : ℂ)
    {i j : Fin n} (hi : ‖u i - z‖ ≤ ρ) (hj : ‖u j - z‖ ≤ ρ) : i = j := by
  have h := ha z
  rw [← hu,Multiset.filter_map,Multiset.card_map,← Finset.filter_val] at h
  exact Finset.card_le_one.mp h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

def Sparse (A : Mat n) : Prop :=
  (∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) ∧
  (∀ i j k, A i j ≠ 0 → A k j ≠ 0 → i = k)

theorem Sparse.bound_diag (hs : Sparse A) (i : Fin n)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖(A * Aᴴ) i i‖ ≤ K^2 := by
  rw [Matrix.mul_apply]
  by_cases hp : ∃ j, A i j ≠ 0
  · obtain ⟨j,hj⟩ := hp
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.conjTranspose_apply,
      norm_mul,norm_star,← pow_two]
    · exact pow_le_pow_left₀ (norm_nonneg _) (h i j) _
    intro k _ hk
    have h0 : A i k = 0 := by_contra fun hh => hk (hs.1 i k j hh hj)
    rw [h0,zero_mul]
  · push Not at hp
    simp [hp,sq_nonneg]

theorem Sparse.norm_le (hs : Sparse A) (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ K := by
  have he : A * Aᴴ = Matrix.diagonal (fun i => (A * Aᴴ) i i) := by
    ext i k
    by_cases hk : i = k
    · subst k; rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ hk, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.conjTranspose_apply]
    by_cases hj : A i j = 0
    · rw [hj,zero_mul]
    · have h0 : A k j = 0 := by_contra fun hn => hk (hs.2 i j k hj hn)
      rw [h0,star_zero,mul_zero]
  apply (sq_le_sq₀ (norm_nonneg _) hK).mp
  rw [pow_two,← CStarRing.norm_self_mul_star,Matrix.star_eq_conjTranspose,
    he,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr (fun i => hs.bound_diag i h)

theorem Sparse.mul_row (hs : Sparse A) (B : Mat n) {i j : Fin n} (ha : A i j ≠ 0) :
    (A * B) i = A i j • B j := by
  funext k
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rfl
  intro l _ hl
  have h0 : A i l = 0 := by_contra fun h => hl (hs.1 i l j h ha)
  rw [h0,zero_mul]

theorem row_le (A : Mat n) (i : Fin n) : ‖A i‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (entry_le A i)

theorem sparse_comparison (F : Chart A K) (G : Chart B K) (hs : Sparse S)
    (hd : 0 ≤ d) (hh : ‖F.S * G.S⁻¹ - S‖ ≤ d) :
    ‖F.S * G.S⁻¹‖ ≤ 1 + (matrixCost n + 1)*d := by
  have hm := matrixCost_pos n
  have hb : ‖S‖ ≤ 1 + d*matrixCost n := by
    apply hs.norm_le (by positivity)
    intro i j
    by_cases hij : S i j = 0
    · rw [hij,norm_zero]; positivity
    have h1 : ‖(S * G.S) i‖ = ‖S i j‖ := by
      rw [hs.mul_row _ hij,norm_smul,G.unit,mul_one]
    have he : (F.S * G.S⁻¹ - S) * G.S = F.S - S * G.S := by
      rw [sub_mul,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr G.inverse),mul_one]
    have h2 := (norm_mul_le _ _).trans (mul_le_mul hh G.norm_bound (norm_nonneg _) hd)
    rw [he,norm_sub_rev] at h2
    rw [← h1,add_comm]
    exact (norm_le_norm_sub_add _ (F.S i)).trans
      (add_le_add ((row_le (S * G.S - F.S) i).trans h2) (F.unit i).le)
  exact (norm_le_norm_sub_add _ S).trans ((add_le_add hh hb).trans_eq (by ring))

namespace Chart
variable (F : Chart A K) (G : Chart B K)

def closePart (ρ : ℝ) : Mat n :=
  Matrix.of fun i j => if ‖F.u i - G.u j‖ ≤ ρ then (F.S * G.S⁻¹) i j else 0

theorem sparse (ha : diskCap 1 ρ A) (hb : diskCap 1 ρ B) :
    Sparse (F.closePart G ρ) := by
  have hh : ∀ i j, F.closePart G ρ i j ≠ 0 → ‖F.u i - G.u j‖ ≤ ρ := by
    intro i j h
    by_contra he
    exact h (ite_eq_right he)
  constructor
  · intro i j k h1 h2
    apply disk_unique G.lab hb (F.u i)
    · rw [norm_sub_rev]; exact hh _ _ h1
    · rw [norm_sub_rev]; exact hh _ _ h2
  · intro i j k h1 h2
    exact disk_unique F.lab ha (G.u j) (hh _ _ h1) (hh _ _ h2)

theorem interlace (i j : Fin n) :
    (F.u i - G.u j) * (F.S * G.S⁻¹) i j = (F.S * (A - B) * G.S⁻¹) i j := by
  have h : G.S⁻¹ * Matrix.diagonal G.u = B * G.S⁻¹ := by
    rw [← G.transform,← mul_assoc,← mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr G.inverse),one_mul]
  rw [sub_mul,mul_comm (G.u j),← Matrix.diagonal_mul,← Matrix.mul_diagonal,
    ← mul_assoc,F.diag,mul_assoc F.S G.S⁻¹,h,mul_sub,sub_mul,mul_assoc F.S B]
  rfl

theorem off_bound (hr : 0 < ρ) (hK : 0 ≤ K) (i j : Fin n) :
    ‖(F.S * G.S⁻¹ - F.closePart G ρ) i j‖ ≤ matrixCost n * K / ρ * ‖A-B‖ := by
  have := matrixCost_pos n
  simp only [Matrix.sub_apply,closePart,Matrix.of_apply]
  split_ifs with h
  · rw [sub_self,norm_zero]; positivity
  rw [sub_zero,div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
  apply (mul_le_mul_of_nonneg_right (le_of_not_ge h) (norm_nonneg _)).trans
  rw [← norm_mul,F.interlace]
  apply (entry_le _ i j).trans
  apply (norm_mul_le _ _).trans
  rw [mul_right_comm (matrixCost n)]
  exact mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right F.norm_bound (norm_nonneg _))) G.bound
      (norm_nonneg _) (by positivity)

def cost (n : ℕ) (K ρ : ℝ) : ℝ :=
  (matrixCost n + 1) * (matrixCost n * (matrixCost n * K / ρ))

theorem cost_nonneg (n : ℕ) (hr : 0 < ρ) (hK : 0 ≤ K) : 0 ≤ cost n K ρ := by
  have := matrixCost_pos n
  unfold cost
  positivity

theorem comparison (hr : 0 < ρ) (hK : 0 ≤ K) (ha : diskCap 1 ρ A) (hb : diskCap 1 ρ B) :
    ‖F.S * G.S⁻¹‖ ≤ 1 + cost n K ρ * ‖A-B‖ := by
  have := matrixCost_pos n
  unfold cost
  rw [mul_assoc _ _ ‖A-B‖,mul_assoc _ _ ‖A-B‖]
  exact sparse_comparison F G (F.sparse G ha hb) (by positivity)
    (norm_of_entries (by positivity) (F.off_bound G hr hK))

end Chart
end Simple
end Crossing
