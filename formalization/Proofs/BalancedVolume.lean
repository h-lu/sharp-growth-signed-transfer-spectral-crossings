module

public import Proofs.RowList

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

theorem Groups.block_dilate_right (G : Groups n) (w : ℕ → ℝ) (Z : Mat n) (i : ℕ) :
    block G (Z * G.dilate w) i = w i • block G Z i := by
  ext k l
  change (Z * G.dilate w) k.val l.val = w i • Z k.val l.val
  rw [dilate,mul_diagonal,group_part l,Complex.real_smul,mul_comm]

theorem Groups.diag_bound (hg : G.valid) (hd : G.diag Z = Z) (hK : 0 ≤ K)
    (hn : ∀ i < G.count, ‖block G Z i‖ ≤ K) :
    ‖Z‖ ≤ matrixCost n * K := by
  apply norm_of_entries hK
  intro a b
  by_cases he : G.group a = G.group b
  · exact (entry_le (block G Z (G.group a)) ⟨a,Groups.mem_part.mpr rfl⟩
      ⟨b,Groups.mem_part.mpr he.symm⟩).trans (hn _ (hg.group_lt a))
  rw [Groups.diag_iff.mp hd a b he,norm_zero]
  exact hK

namespace Terminal

def liftRate (T : Terminal n) (x : ℝ) (i : ℕ) := exp (low T.G T.A i T.b x / T.ε)
def liftMat (T : Terminal n) (x : ℝ) := T.G.dilate (T.liftRate x)
def balanced (T : Terminal n) (x : ℝ) := T.liftMat x * T.H x

theorem ordered_rows (ho : T.ordering x r) : T.G.orderedRows (T.rowImage x) := by
  intro i hi j hj u hu v hv
  have hl := ho.2 j (by unfold Groups.last;omega) j le_rfl i ⟨hj,hi⟩ u hu v hv
  exact (one_le_div hl.1).mp (ho.1.le.trans hl.2)

theorem lift_pos (T : Terminal n) (x : ℝ) (i : ℕ) : 0 < T.liftRate x i := exp_pos _

namespace data
variable (h : T.data M L g F H₀)
include h

theorem row_orthogonal (hr : T.rowIdentity) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    T.G.diag (T.rowImage x * (T.rowImage x)ᴴ) = T.rowImage x * (T.rowImage x)ᴴ := by
  rw [h.propagated hr,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (T.V x)]
  exact Groups.diag_mul (Groups.diag_mul (h.Vdiag hx) (gram_diag_blocks T.G (h.invertX hs)))
    (Groups.diag_star (h.Vdiag hx))

theorem lift_anti (he : 0 < T.ε) (hx : x ∈ Icc T.c T.b) :
    AntitoneOn (T.liftRate x) (Iio T.G.count) := by
  intro i hi j hj hij
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (h.sep.action_anti (Nat.sub_le_sub_right (T.G.q_mono hij) _)
    (h.sep.groups.low_lt hj) hx (right_mem_Icc.mpr hx.2)) he.le

theorem lift_sum (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hx : x ∈ Icc T.c T.b) (hk : k ≤ n) :
    ∑ l : Fin k, low T.G T.A (T.G.group (Fin.castLE hk l)) T.b x = S T.A k T.b x := by
  have hi (l : Fin k) (_ : l ∈ Finset.univ) :
      IntervalIntegrable (T.ν (T.G.group (Fin.castLE hk l))) volume x T.b :=
    h.sep.alphaInt (h.sep.groups.low_lt (h.sep.groups.group_lt _)) hx (right_mem_Icc.mpr hx.2)
  have hu := intervalIntegral.integral_finsetSum hi
  refine hu.symm.trans (intervalIntegral.integral_congr ?_)
  intro t ht
  rw [uIcc_of_le hx.2] at ht
  simp only [sigma_sum hk]
  exact Finset.sum_congr rfl fun l _ => (h.coord_nu hs ⟨hx.1.trans ht.1,ht.2⟩ (Fin.castLE hk l)).symm

theorem lift_volume (he : 0 < T.ε) (ht : H₀*T.ε ≤ 1/2) (hr : T.rowIdentity)
    (hs : simplePairs T.G T.A T.c T.b M₂ δ) (hx : x ∈ Icc T.c T.b) (hk : k ≤ n)
    (ho : T.ordering x r) :
    vol k (T.balanced x * T.R) = exp (S T.A k T.b x/T.ε) * vol k (T.rowImage x) := by
  have hw := h.lift_anti he hx
  have hz := Groups.sv_weight h.sep.groups (ordered_rows ho) (h.row_orthogonal hr ht hx)
    (fun i _ => T.lift_pos x i) hw
  rw [balanced,Matrix.mul_assoc,vol_product _ hk,vol_product _ hk,← Fin.prod_univ_eq_prod_range,
    ← Fin.prod_univ_eq_prod_range,← h.lift_sum hs hx hk, Finset.sum_div, exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => hz (Fin.castLE hk l)


theorem Hdet (hx : x ∈ Icc T.c T.b) : (T.H x).det ≠ 0 :=
  det_prod (h.Vdet hx) (det_inv (h.Vdet (right_mem_Icc.mpr h.sep.cb.le)))

theorem Hinv (_hx : x ∈ Icc T.c T.b) : (T.H x)⁻¹ = T.V T.b * (T.V x)⁻¹ := by
  rw [H,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (h.Vdet (right_mem_Icc.mpr h.sep.cb.le)))]

theorem Hdiag (hx : x ∈ Icc T.c T.b) : T.G.diag (T.H x) = T.H x :=
  Groups.diag_mul (h.Vdiag hx) (Groups.diag_inv (h.Vdiag (right_mem_Icc.mpr h.sep.cb.le))
    (h.Vdet (right_mem_Icc.mpr h.sep.cb.le)))

theorem balanceDet (hx : x ∈ Icc T.c T.b) : (T.balanced x).det ≠ 0 :=
  det_prod (Groups.dilate_det h.sep.groups (fun i _ => T.lift_pos x i)) (h.Hdet hx)

theorem balance_bound (he : 0 < T.ε) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hx : x ∈ Icc T.c T.b) (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε)) :
    ‖T.balanced x‖ ≤ matrixCost n * exp D ∧ ‖(T.balanced x)⁻¹‖ ≤ matrixCost n * exp D := by
  have hd := Groups.diag_mul (T.G.dilate_diag (T.liftRate x)) (h.Hdiag hx)
  have hb := right_mem_Icc.mpr hx.2
  constructor
  · apply Groups.diag_bound h.sep.groups hd (exp_pos _).le
    intro i hi
    rw [Groups.block_dilate,norm_smul,Real.norm_of_nonneg (T.lift_pos _ _).le]
    apply (mul_le_mul_of_nonneg_left (hu _ hx _ hb i hi).2 (T.lift_pos _ _).le).trans
    rw [liftRate,← exp_add]
    exact le_of_eq (congrArg exp (by field_simp;ring))
  apply Groups.diag_bound h.sep.groups (Groups.diag_inv hd (h.balanceDet hx)) (exp_pos _).le
  intro i hi
  rw [Matrix.mul_inv_rev,h.Hinv hx,Groups.dilate_inv h.sep.groups
    (fun i _ => T.lift_pos x i),Groups.block_dilate_right,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (T.lift_pos _ _).le)]
  apply (mul_le_mul_of_nonneg_left (hu _ hx _ hb i hi).1 (inv_nonneg.mpr (T.lift_pos _ _).le)).trans
  rw [h.high_low hs hx hb hi,liftRate,← exp_neg,← exp_add]
  exact le_of_eq (congrArg exp (by field_simp;ring))

end data
end Terminal
end Crossing

