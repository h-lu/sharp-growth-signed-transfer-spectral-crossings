module

public import Proofs.DetEstimate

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

theorem rect_diag_max {I : Rows n} [Nonempty I] (hd : G.diag Z = Z) :
    ∃ k ∈ I, ‖rect Z I I‖ ≤ matrixCost n * ‖block G Z (G.group k)‖ := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image I (fun k => ‖block G Z (G.group k)‖)
    (Finset.nonempty_coe_sort.mp ‹Nonempty I›)
  exact ⟨k,hk,rect_diag_bound hd (norm_nonneg _) hm⟩

namespace Terminal

def weighted (T : Terminal n) (o : Gauge) (W : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  exp (max (T.loss o W i) 0 / T.ε) * T.χ i x

def load (T : Terminal n) (o : Gauge) (W : ℕ → ℝ) (i : ℕ) :=
  exp (T.loss o W i / T.ε)

namespace data
variable (h : T.data M L g F H₀)
include h

theorem firstCut : 0 < T.G.last := by have := h.sep.two;unfold Groups.last;omega

theorem Qof_le {R : ℝ} (hR : ∀ i < T.G.last,
    exp (max (T.lossAt o W Z i) 0 / T.ε) * T.χ i x ≤ R) : T.Qof o W Z x ≤ R := by
  refine csSup_le ⟨_,0,h.firstCut,rfl⟩ ?_
  rintro r ⟨i,hi,rfl⟩
  exact hR _ hi

theorem Q_le {R : ℝ} (hR : ∀ i < T.G.last, T.weighted o W i x ≤ R) :
    T.Q o W x ≤ R := h.Qof_le hR

omit h in
theorem weighted_le (hi : i < T.G.last) (x : ℝ) :
    T.weighted o W i x ≤ T.Q o W x := by
  have hb : BddAbove {r : ℝ | ∃ j < T.G.last, r = T.weighted o W j x} := by
    apply Set.Finite.bddAbove
    refine ((finite_Iio T.G.last).image (fun j => T.weighted o W j x)).subset ?_
    rintro r ⟨j,hj,rfl⟩
    exact ⟨j,hj,rfl⟩
  exact le_csSup hb ⟨i,hi,rfl⟩

theorem Qpos (o : Gauge) (W : ℕ → ℝ) (hx : x ∈ Icc T.c T.b) : 0 < T.Q o W x :=
  (mul_pos (exp_pos _) (h.chiPos h.firstCut hx)).trans_le
    (weighted_le (o := o) (W := W) h.firstCut x)

theorem chi_le (he : 0 < T.ε) (hi : i < T.G.last) (hx : x ∈ Icc T.c T.b)
    (o : Gauge) (W : ℕ → ℝ) : T.χ i x ≤ T.Q o W x :=
  (le_mul_of_one_le_left (h.chiPos hi hx).le (Real.one_le_exp
    (div_nonneg (le_max_right _ _) he.le))).trans (weighted_le hi x)

theorem load_le (he : 0 < T.ε) (hi : i < T.G.last) (hx : x ∈ Icc T.c T.b)
    (o : Gauge) (W : ℕ → ℝ) : T.load o W i * T.χ i x ≤ T.Q o W x :=
  (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (le_max_left _ _) he.le)) (h.chiPos hi hx).le).trans (weighted_le hi x)


theorem ratio_decay (hf : T.factorization C μ) (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc t T.b)
    (hi : i < T.G.last) :
    T.χ i x ≤ (matrixCost n)^2 * C * exp (-μ * (x-t)/T.ε) * T.χ i t := by
  have hg := h.sep.groups
  let _ := hg.tail_ne hi
  let _ := hg.head_ne (hi.trans hg.last_lt)
  have h' := show x ∈ Icc T.c T.b from ⟨ht.1.trans hx.1,hx.2⟩
  have hv := h.Vdiag h'
  have hd := h.Vdet h'
  obtain ⟨k,hk,htail⟩ := rect_diag_max (I := T.G.tailRows i) hv
  obtain ⟨l,hl,hhead⟩ := rect_diag_max (I := T.G.headRows i) (Groups.diag_inv hv hd)
  rw [← ((T.G.head_stable i).invert hv hd).2,←Groups.block_inv hv hd] at hhead
  have hk' := Groups.mem_tail.mp hk
  have hl' := Groups.mem_head.mp hl
  let j := T.G.group k
  let m := T.G.group l
  let X := block T.G (T.V x)
  let Y := block T.G (T.V t)
  have hd' (p : ℕ) : IsUnit (Y p).det :=
    isUnit_iff_ne_zero.mpr (Groups.block_det (h.Vdiag ht) (h.Vdet ht) _)
  have h₁ : ‖X j‖ ≤ ‖X j * (Y j)⁻¹‖ * ‖rect (T.V t) (T.G.tailRows i) (T.G.tailRows i)‖ := by
    calc
      _ = ‖X j * (Y j)⁻¹ * Y j‖ := by rw [Matrix.nonsing_inv_mul_cancel_right _ _ (hd' j)]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (late_bound hg (hg.group_lt k) hk' _) (norm_nonneg _))
  have h₂ : ‖(X m)⁻¹‖ ≤ ‖(rect (T.V t) (T.G.headRows i) (T.G.headRows i))⁻¹‖ *
      ‖Y m * (X m)⁻¹‖ := by
    calc
      _ = ‖(Y m)⁻¹ * (Y m * (X m)⁻¹)‖ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ (hd' m)]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (early_bound hg (h.Vdiag ht) (h.Vdet ht) (hi.trans hg.last_lt) hl') (norm_nonneg _))
  have hC := (matrixCost_pos n).le
  have ha := htail.trans (mul_le_mul_of_nonneg_left h₁ hC)
  have hb := hhead.trans (mul_le_mul_of_nonneg_left h₂ hC)
  apply (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)).trans
  trans (matrixCost n)^2 * (‖X j * (Y j)⁻¹‖ * ‖Y m * (X m)⁻¹‖) * T.χ i t
  · exact le_of_eq (by unfold χ;dsimp;ring)
  rw [mul_assoc (matrixCost n ^ 2) C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hf.2 t ht x hx _ (hg.group_lt k) _ (hl'.trans_lt hk')) (sq_nonneg _)) (h.chiPos hi ht).le

theorem decay (hf : T.factorization C μ) (hC : 0 < C) (o : Gauge) (W : ℕ → ℝ) :
    T.decay o W ((matrixCost n)^2 * C) μ := by
  intro t ht x hx
  apply h.Q_le
  intro i hi
  let d := (matrixCost n)^2 * C * exp (-μ*(x-t)/T.ε)
  unfold weighted
  apply (mul_le_mul_of_nonneg_left (h.ratio_decay hf ht hx hi) (exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weighted_le hi t) (show 0 ≤ d by unfold d;positivity)


theorem Q_after (he : 0 < T.ε) (hC : 0 < C) (hm : 0 < μ)
    (hd : T.decay o W C μ) (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc t T.b) :
    T.Q o W x ≤ C * T.Q o W t := by
  apply (hd _ ht _ hx).trans
  have hl : -μ * (x-t) / T.ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (sub_nonneg.mpr hx.1)) he.le
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le
    (exp_le_one_iff.mpr hl)) (h.Qpos _ _ ht).le

theorem decay_mono (hd : T.decay o W C μ) (hk : C ≤ K) : T.decay o W K μ := by
  intro t ht x hx
  exact (hd t ht x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (exp_pos _).le) (h.Qpos _ _ ht).le)

end data
end Terminal
end Crossing

