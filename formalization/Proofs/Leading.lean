module

public import Proofs.PrefixVolume

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

theorem prefix_mul (X V : Mat n) (I : Rows n)
    (h : ∀ k ∈ I, ∀ l ∉ I, V k l = 0) :
    prefixVolume (V * X) I = ‖(rect V I I).det‖ * prefixVolume X I := by
  have he : rows (V * X) I = rect V I I * rows X I := by
    ext k l
    change (V*X) k.val l = ∑ j : I, V k.val j.val * X j.val l
    rw [Matrix.mul_apply,Finset.sum_coe_sort I (fun j => V k.val j * X j l)]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
      rw [h k k.property j hj,zero_mul])).symm
  rw [prefixVolume,he,conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (rect V I I),
    det_mul,det_mul,det_conjTranspose,norm_mul,norm_mul,norm_star,prefixVolume,
    show ∀ a b : ℝ, a*b*a = a^2*b from fun _ _ => by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem prefix_right_le (X Z : Mat n) (I : Rows n) :
    prefixVolume (X * Z) I ≤ prefixVolume X I * vol I.card Z := by
  rw [prefix_as_norm,wedge_mul,← mul_assoc,prefix_as_norm]
  exact norm_mul_le _ _

theorem prefix_right_ge (X : Mat n) (hz : Z.det ≠ 0) (I : Rows n) :
    prefixVolume X I ≤ prefixVolume (X * Z) I * vol I.card Z⁻¹ := by
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hz)]
    using prefix_right_le (X*Z) Z⁻¹ I

theorem prefix_one (I : Rows n) : prefixVolume 1 I = 1 := by
  rw [prefix_as_norm,wedge_one,mul_one,pin_norm]

namespace Groups

theorem lower.prefix (h : G.lower V) (X : Mat n) (i : ℕ) :
    prefixVolume (V * X) (G.headRows i) = G.Dvol V i * prefixVolume X (G.headRows i) := by
  apply prefix_mul
  intro k hk l hl
  exact h _ _ ((mem_head.mp hk).trans_lt (lt_of_not_ge (mt mem_head.mpr hl)))

theorem lowerUnit.prefix (h : G.lowerUnit V) (hG : G.valid) (X : Mat n) (i : ℕ) :
    prefixVolume (V*X) (G.headRows i) = prefixVolume X (G.headRows i) := by
  have ht : (rect V (G.headRows i) (G.headRows i)).IsLowerTriangular := by
    intro k l hkl
    have he : k.val < l.val := hkl
    exact (h _ _ (hG.mono he.le)).trans (one_apply_ne he.ne)
  rw [h.lower.prefix,Dvol,det_of_isLowerTriangular _ ht,Finset.prod_eq_one,norm_one,one_mul]
  intro k _
  exact (h _ _ le_rfl).trans (one_apply_eq _)

def front (G : Groups n) (i : ℕ) : Index n (G.q i) := rowIndex (G.headRows i)

theorem index_front (G : Groups n) (i : ℕ) : indexSet (G.front i) = G.headRows i :=
  index_rows _

theorem prefix_front (G : Groups n) (i : ℕ) (X : Mat n) :
    prefixVolume X (G.headRows i) = ‖pin (G.front i) * wedge (G.q i) X‖ :=
  prefix_as_norm _ _

theorem hits_zero {a : Index n (G.q i)} : G.hits i a = 0 ↔ a = G.front i := by
  rw [hits,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro h
    apply index_eq
    intro j
    rw [index_front,mem_head]
    exact le_of_not_gt fun he => h (Finset.mem_univ _) (mem_tail.mpr he)
  rintro rfl j _ hj
  exact (mem_tail.mp hj).not_ge (mem_head.mp (Finset.orderEmbOfFin_mem _ rfl j))

theorem remainder (hg : G.valid) (hi : i < G.last)
    (hV : G.diag V = V) (hv : V.det ≠ 0) (X : Mat n) (hr : G.ratio V i ≤ 1) :
    let W := wedge (G.q i) (V*X)
    ‖W - pin (G.front i) * W‖ ≤ G.Dvol V i * G.ratio V i * vol (G.q i) X := by
  have h := filter_vol (p := fun k => k ≠ 0) hg hi hV hv X (G.ratio_nonneg V i)
    (fun k hk => pow_le_of_le_one (G.ratio_nonneg _ _) hr hk)
  apply le_trans _ h
  apply le_of_eq
  congr 1
  ext a b
  rw [Matrix.sub_apply,pin,diagonal_mul,Matrix.of_apply]
  simp only [ne_eq,hits_zero,Pi.single_apply]
  split_ifs <;> simp

theorem leading (hV : G.diag V = V) (X B : Mat n) (i : ℕ) :
    let I := G.headRows i
    ‖wedge (G.q i) B * (pin (G.front i) * wedge (G.q i) (V*X))‖ =
      prefixVolume Bᴴ I * (G.Dvol V i * prefixVolume X I) := by
  dsimp only
  rw [pin_mul_norm,← (lower_of_diag hV).prefix,prefix_front,prefix_front,
    wedge_star,← Matrix.l2_opNorm_conjTranspose (wedge (G.q i) B * pin _),
    conjTranspose_mul,pin_star]

end Groups
end Crossing

