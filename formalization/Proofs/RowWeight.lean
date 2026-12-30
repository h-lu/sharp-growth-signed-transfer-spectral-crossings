module

public import Proofs.PairSpectrum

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

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem weighted_hermitian {X : Matrix ι ι ℂ} (hx : X.IsHermitian) (r : ℝ) :
    (r • X).charpoly.roots =
      Finset.univ.val.map (fun i => r • (hx.eigenvalues i : ℂ)) := by
  have hb : (r • X).charpoly =
      (Matrix.diagonal (r • (fun i => (hx.eigenvalues i : ℂ)))).charpoly := by
    conv_lhs => rw [hx.spectral_theorem,Unitary.conjStarAlgAut_apply,
      ← Matrix.smul_mul,← Matrix.mul_smul,Matrix.mul_assoc,charpoly_mul_comm,
      Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.mul_one]
    rw [Matrix.diagonal_smul]
    rfl
  have hd (d : ι → ℂ) : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [charpoly_diagonal,Polynomial.roots_prod]
    · simp
    simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [hb,hd];rfl

theorem rowSV_smul (A : Matrix ι κ ℂ) (hr : 0 ≤ r) :
    rowSV (r • A) = (rowSV A).map (fun u => r*u) := by
  have hh := isHermitian_mul_conjTranspose_self A
  have ht := weighted_hermitian hh 1
  rw [one_smul] at ht
  rw [rowSV,rowSV,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    weighted_hermitian hh,ht,Multiset.map_map,Multiset.map_map,Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [←sq,-Complex.ofReal_pow, Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr]

theorem rowSV_nonneg {A : Matrix ι κ ℂ} {u : ℝ} (hu : u ∈ rowSV A) : 0 ≤ u := by
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hu
  exact sqrt_nonneg _
end


namespace Groups
variable {w : ℕ → ℝ}

def dilate (G : Groups n) (w : ℕ → ℝ) : Mat n :=
  Matrix.diagonal fun k => (w (G.group k) : ℂ)

theorem dilate_diag (G : Groups n) (w : ℕ → ℝ) : G.diag (G.dilate w) = G.dilate w :=
  diag_iff.mpr fun _ _ h => Matrix.diagonal_apply_ne _ (fun e => h (congrArg _ e))

theorem dilate_inv (hg : G.valid) (hw : ∀ i < G.count, 0 < w i) :
    (G.dilate w)⁻¹ = G.dilate (fun i => (w i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [dilate,dilate,diagonal_mul_diagonal]
  convert (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) = 1) using 2
  funext k
  simp [(hw _ (hg.group_lt k)).ne']

theorem dilate_det (hg : G.valid) (hw : ∀ i < G.count, 0 < w i) : (G.dilate w).det ≠ 0 := by
  rw [dilate,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => Complex.ofReal_ne_zero.mpr (hw _ (hg.group_lt k)).ne')

theorem dilate_left (G : Groups n) (w : ℕ → ℝ) (Z : Mat n) (k l : Fin n) :
    (G.dilate w * Z) k l = w (G.group k) • Z k l := by rw [dilate,diagonal_mul,Complex.real_smul]

theorem rows_dilate (G : Groups n) (w : ℕ → ℝ) (Z : Mat n) (i : ℕ) :
    rows (G.dilate w * Z) (G.part i) = w i • rows Z (G.part i) := by
  ext k l
  change (G.dilate w * Z) k.val l = w i • Z k.val l
  rw [dilate_left,group_part k]

theorem block_dilate (G : Groups n) (w : ℕ → ℝ) (Z : Mat n) (i : ℕ) :
    block G (G.dilate w * Z) i = w i • block G Z i := by
  ext k l
  change (G.dilate w * Z) k.val l.val = w i • Z k.val l.val
  rw [dilate_left,group_part k]

theorem diag_dilate (h : G.diag (Z*Zᴴ) = Z*Zᴴ) (w : ℕ → ℝ) :
    G.diag (G.dilate w * Z * (G.dilate w * Z)ᴴ) = G.dilate w * Z * (G.dilate w * Z)ᴴ := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (G.dilate w)]
  exact diag_mul (diag_mul (G.dilate_diag w) h) (diag_star (G.dilate_diag w))

end Groups
end Crossing

