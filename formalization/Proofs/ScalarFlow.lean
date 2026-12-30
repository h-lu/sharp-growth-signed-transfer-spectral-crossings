module

public import Proofs.Liouville

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {a b t x : ℝ}

def scalarPath (n : ℕ) (f : ℝ → ℂ) : Path n := fun u => f u • (1 : Mat n)

theorem scalar_int (n : ℕ) {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (scalarPath n f) volume a b :=
  intervalIntegrable_iff.mpr
    (((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Mat n)).integrableOn_comp hf.def')

theorem scalar_U (n : ℕ) {f : ℝ → ℂ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    U (scalarPath n f) ε x t = Complex.exp ((∫ u in t..x, f u) / (ε : ℂ)) • (1 : Mat n) := by
  let g := fun x => (∫ u in t..x, f u) / (ε : ℂ)
  let Y := fun x => Complex.exp (g x) • (1 : Mat n)
  have he : Evolves (scalarPath n f) ε a b Y := by
    constructor
    · apply ac_smooth (f := fun v => ∫ u in t..v, f u)
        (g := fun z : ℂ => Complex.exp (z / (ε : ℂ)) • (1 : Mat n)) _ (primitive_ac hf ht)
      exact (Complex.contDiff_exp.comp (contDiff_id.div_const _)).smul contDiff_const
    · rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hab]
      filter_upwards [hf.ae_hasDerivAt_integral] with u hu h
      have h' : HasDerivAt g (f u / (ε : ℂ)) u := (hu h t ht).div_const _
      have heq : ε⁻¹ • (scalarPath n f u * Y u) =
          (Complex.exp (g u) * (f u / (ε : ℂ))) • (1 : Mat n) := by
        unfold scalarPath Y
        rw [smul_mul_assoc, one_mul, smul_smul, ← smul_assoc, Complex.real_smul,
          Complex.ofReal_inv, div_eq_mul_inv]
        congr 1
        ring
      rw [heq]
      exact h'.cexp.smul_const _
  have hi := scalar_int n hf
  apply (evolves_U hab hi ht ε).unique he hab hi ht _ hx
  simp [Volterra.U_self hi ht, Y, g]

theorem scalar_roots (n : ℕ) (z : ℂ) :
    roots (z • (1 : Mat n)) = Multiset.replicate n z := by
  rw [roots, Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

theorem scalar_parts (n : ℕ) (z : ℂ) :
    parts (z • (1 : Mat n)) = List.replicate n z.re := by
  refine List.eq_replicate_iff.mpr ⟨parts_length _, ?_⟩
  intro b hb
  rw [parts, scalar_roots, Multiset.map_replicate, Multiset.mem_sort, Multiset.mem_replicate] at hb
  exact hb.2

theorem scalar_sigma (n j : ℕ) (z : ℂ) :
    sigma j (z • (1 : Mat n)) = (min j n : ℕ) * z.re := by
  simp [sigma, scalar_parts, List.take_replicate, List.sum_replicate, nsmul_eq_mul]

theorem real_scalar (n : ℕ) (u : ℝ) : u • (1 : Mat n) = (u : ℂ) • (1 : Mat n) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem wedge1_smul (B : Mat n) (z : ℂ) : wedge 1 (z • B) = z • wedge 1 B := by
  ext i j
  rw [wedge, Matrix.of_apply, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.smul_apply, wedge, Matrix.of_apply, Matrix.det_fin_one]
  rfl

end Crossing

