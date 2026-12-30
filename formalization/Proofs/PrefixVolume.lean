module

public import Proofs.RescaleTail

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

section Pin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pin (i : ι) : Matrix ι ι ℂ := Matrix.diagonal (Pi.single i 1)

omit [Fintype ι] in
theorem pin_star (i : ι) : (pin i)ᴴ = pin i := by
  simp [pin]

theorem pin_sq (i : ι) : pin i * pin i = pin i := by
  rw [pin,diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : a = i <;> simp [h]

theorem pin_norm (i : ι) : ‖pin i‖ = 1 := by rw [pin,l2_opNorm_diagonal,Pi.norm_single,norm_one]

theorem sandwich_pin (A : Matrix ι ι ℂ) (i : ι) : pin i * A * pin i = A i i • pin i := by
  ext j k
  rw [pin,mul_diagonal,diagonal_mul,Matrix.smul_apply]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k; simp
    simp [hk,Ne.symm hk]
  by_cases hk : k = i
  · subst k
    simp [hj]
  simp [hj,hk,diagonal_apply]

theorem pin_sq_norm (A : Matrix ι ι ℂ) (i : ι) :
    ‖pin i * A‖ ^ 2 = ‖(A * Aᴴ) i i‖ := by
  rw [sq,← CStarRing.norm_self_mul_star, star_eq_conjTranspose,conjTranspose_mul,
    pin_star,← mul_assoc,mul_assoc (pin i) A,sandwich_pin,norm_smul,pin_norm,mul_one]

theorem pin_mul_norm (B A : Matrix ι ι ℂ) (i : ι) :
    ‖B * (pin i * A)‖ = ‖B * pin i‖ * ‖pin i * A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,pin_sq_norm,sq,← CStarRing.norm_self_mul_star,star_eq_conjTranspose,
    conjTranspose_mul,mul_assoc,←mul_assoc (pin i * A),conjTranspose_mul,pin_star,
    ← mul_assoc (pin i * A),mul_assoc (pin i) A,sandwich_pin,smul_mul_assoc,mul_smul_comm,
    norm_smul,sq,← CStarRing.norm_self_mul_star,star_eq_conjTranspose,
    conjTranspose_mul,pin_star,mul_assoc,← mul_assoc (pin i),pin_sq,mul_comm]

end Pin

def rowIndex (I : Rows n) : Index n I.card := I.orderEmbOfFin rfl

theorem index_rows (I : Rows n) : indexSet (rowIndex I) = I := by
  ext k
  simp only [indexSet, Finset.mem_image,Finset.mem_univ,true_and]
  exact Set.ext_iff.mp (I.range_orderEmbOfFin rfl) k

theorem wedge_entry (X : Mat n) (I : Rows n) :
    wedge I.card X (rowIndex I) (rowIndex I) = (rect X I I).det :=
  det_submatrix_equiv_self (I.orderIsoOfFin rfl).toEquiv (rect X I I)

theorem prefix_as_norm (X : Mat n) (I : Rows n) :
    prefixVolume X I = ‖pin (rowIndex I) * wedge I.card X‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (pin (rowIndex I) * wedge I.card X)),
    pin_sq_norm,← wedge_star,← wedge_mul,wedge_entry,Groups.gram_rect,prefixVolume]

theorem prefix_pos (h : X.det ≠ 0) (I : Rows n) : 0 < prefixVolume X I :=
  Real.sqrt_pos.mpr (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (prefix_gram_unit I h)))

theorem prefix_le (X : Mat n) (I : Rows n) : prefixVolume X I ≤ vol I.card X := by
  rw [prefix_as_norm]
  exact (norm_mul_le _ _).trans_eq (by rw [pin_norm,one_mul];rfl)

theorem vol_pos (h : X.det ≠ 0) (hq : q ≤ n) : 0 < vol q X := by
  have hp := (prefix_pos h (Finset.univ.image (Fin.castLE hq))).trans_le (prefix_le _ _)
  simpa [Finset.card_image_of_injective _ (Fin.castLE_injective hq)] using hp

end Crossing

