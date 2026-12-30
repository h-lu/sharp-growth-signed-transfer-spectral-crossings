module

public import Proofs.Orbit
public import Proofs.Binet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ}

def sv (B : Mat n) := (Matrix.toEuclideanLin B).singularValues

def gramDiag (B : Mat n) : Fin n → ℂ := fun i => ((sv B i)^2 : ℝ)

theorem gram_basis (B : Mat n) : ∃ U : unitary (Mat n),
    Bᴴ * B * U.val = U.val * Matrix.diagonal (gramDiag B) := by
  let T := Matrix.toEuclideanLin B
  have hn : Module.finrank ℂ (Vec n) = n := by simp [Vec]
  let E := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let U : unitary (Mat n) := ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix E.toBasis,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary E⟩
  refine ⟨U,?_⟩
  ext i k
  have he : act (Bᴴ * B) (E k) = gramDiag B k • E k := by
    rw [act_mul, act, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    unfold gramDiag sv
    rw [LinearMap.sq_singularValues_fin _ hn]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn k
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrArg (fun v : Vec n => v i) he

theorem gram_charpoly (B : Mat n) :
    (B * Bᴴ).charpoly = (Matrix.diagonal (gramDiag B)).charpoly := by
  obtain ⟨U,hU⟩ := gram_basis B
  rw [Matrix.charpoly_mul_comm]
  calc
    _ = (Bᴴ * B * U.val * (star U).val).charpoly := by
      rw [Matrix.mul_assoc, Unitary.coe_mul_star_self, mul_one]
    _ = _ := by
      rw [hU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]


theorem roots_diagonal (d : Fin n → ℂ) :
    (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem rowSV_eq (B : Mat n) :
    rowSV B = (Finset.range n).val.map (sv B) := by
  have e : Finset.range n = Finset.univ.map (Fin.valEmbedding (n := n)) := by
    rw [Finset.map_eq_image]
    exact Finset.image_fin_univ.symm
  rw [rowSV, gram_charpoly, roots_diagonal, e, Finset.map_val, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  exact Real.sqrt_sq (LinearMap.singularValues_nonneg (Matrix.toEuclideanLin B) i)

theorem wedge_diagonal (j : ℕ) (d : Fin n → ℂ) :
    wedge j (Matrix.diagonal d) = Matrix.diagonal (fun I : Index n j => ∏ k, d (I k)) := by
  ext I J
  rw [wedge, Matrix.of_apply]
  by_cases h : I = J
  · subst J
    rw [Matrix.submatrix_diagonal _ I I.injective, Matrix.det_diagonal, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ : ∃ i, I i ∉ indexSet J := by
      by_contra! h'
      exact h (index_eq I J h')
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro k
    exact Matrix.diagonal_apply_ne d (fun e => hi (e.symm ▸ index_mem J k))

theorem index_val_le (I : Index n j) (i : Fin j) : i.val ≤ (I i).val := by
  cases j with
  | zero => exact Fin.elim0 i
  | succ j =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hh : (I i.castSucc).val < (I i.succ).val := I.strictMono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hh)

def wedgeUnitary (j : ℕ) (U : unitary (Mat n)) : unitary (Compound n j) :=
  ⟨wedge j U.val, by
    constructor
    · change (wedge j U.val)ᴴ * wedge j U.val = 1
      rw [← wedge_star, ← wedge_mul, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
        wedge_one]
    · change wedge j U.val * (wedge j U.val)ᴴ = 1
      rw [← wedge_star, ← wedge_mul, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, Unitary.coe_mul_star_self,
        wedge_one]⟩

theorem vol_sq_gram (j : ℕ) (B : Mat n) :
    vol j B ^ 2 = vol j (Matrix.diagonal (gramDiag B)) := by
  obtain ⟨U,hU⟩ := gram_basis B
  have he := congrArg (fun A => ‖wedge j A‖) hU
  simp only [wedge_mul, wedge_star] at he
  change ‖star (wedge j B) * wedge j B * (wedgeUnitary j U).val‖ =
    ‖(wedgeUnitary j U).val * wedge j (Matrix.diagonal (gramDiag B))‖ at he
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    CStarRing.norm_star_mul_self, ← pow_two] at he
  exact he

theorem wedge_diagonal_norm (d : Fin n → ℂ) (ha : Antitone fun i => ‖d i‖) (hj : j ≤ n) :
    vol j (Matrix.diagonal d) = ∏ i : Fin j, ‖d (Fin.castLE hj i)‖ := by
  rw [vol, wedge_diagonal, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Finset.prod_nonneg (fun _ _ =>
    norm_nonneg _))).mpr fun I => ?_) ?_
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ha (index_val_le I i)
  · have h := norm_le_pi_norm (fun I : Index n j => ∏ i, d (I i)) (Fin.castLEOrderEmb hj)
    rw [norm_prod] at h
    exact h

theorem sv_nonneg (B : Mat n) (k : ℕ) : 0 ≤ sv B k :=
  LinearMap.singularValues_nonneg _ _

theorem vol_product (B : Mat n) (hj : j ≤ n) :
    vol j B = ∏ i ∈ Finset.range j, sv B i := by
  have hD : ∀ i : Fin n, ‖gramDiag B i‖ = (sv B i)^2 :=
    fun i => Complex.norm_of_nonneg (sq_nonneg _)
  have ha : Antitone fun i => ‖gramDiag B i‖ := by
    intro i k h
    simp only [hD]
    exact pow_le_pow_left₀ (sv_nonneg _ _) ((Matrix.toEuclideanLin B).singularValues_antitone h) 2
  have he := vol_sq_gram j B
  rw [wedge_diagonal_norm _ ha hj] at he
  simp only [hD, Fin.val_castLE, Finset.prod_pow, Fin.prod_univ_eq_prod_range] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun i _ => sv_nonneg B i))).mp he

namespace Support

theorem volumeInterpretation {n : ℕ} (B : Mat n) :
    let s := (Matrix.toEuclideanLin B).singularValues
    rowSV B = (Finset.range n).val.map s ∧
    ∀ j ∈ Icc 1 n, vol j B = ∏ i ∈ Finset.range j, s i := by
  exact ⟨rowSV_eq B,fun _ hj => vol_product B hj.2⟩

end Support
end Crossing
