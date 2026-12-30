module

public import Proofs.PhaseRemainder
public import Proofs.BalancedVolume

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

namespace Terminal

def linked (T : Terminal n) (x t : ℝ) (Z : Mat n) :=
  U (T.Λ + T.errorPath) T.ε x t * Z * T.osc x t

def comparison (T : Terminal n) (x t : ℝ) := T.linked x t (1 + T.ε • T.mix t)

theorem initial_comparison (T : Terminal n) (x : ℝ) :
    T.comparison x x = 1 + T.ε • T.mix x := by
  rw [comparison,linked,U_aa,T.osc_initial,one_mul,mul_one]

namespace data
variable (h : T.data M L g F H₀) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
  (hp : eigenFrame T.G T.A T.P T.c T.b F)
include h

theorem final_comparison (hx : x ∈ Icc T.c T.b) :
    T.comparison x T.b = T.H x * (T.phase x)⁻¹ + T.ε • T.linked x T.b (T.mix T.b) := by
  rw [comparison,linked,linked,←h.Vratio (right_mem_Icc.mpr h.sep.cb.le) hx,osc_final,H,
    mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul]

def linkCost (n : ℕ) (F L D : ℝ) := matrixCost n * exp (D + phaseCost L F)
omit h in
theorem linkCost_pos (n : ℕ) (F L D : ℝ) : 0 < linkCost n F L D :=
  mul_pos (matrixCost_pos _) (exp_pos _)

include hs hp
theorem link_bound (he : 0 < T.ε) (hx : x ∈ Icc T.c T.b) (ht : t ∈ Icc x T.b)
    (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε)) (hd : T.G.diag Z = Z) :
    ‖T.linked x t Z‖ ≤ linkCost n F L D * ‖Z‖ := by
  have ht' : t ∈ Icc T.c T.b := ⟨hx.1.trans ht.1,ht.2⟩
  have hf := Groups.diag_mul (h.Vdiag hx) (Groups.diag_inv (h.Vdiag ht') (h.Vdet ht'))
  rw [linked,← h.Vratio ht' hx,linkCost,mul_assoc (matrixCost n)]
  apply Groups.diag_bound h.sep.groups
    (Groups.diag_mul (Groups.diag_mul hf hd) (T.osc_diag x t)) (by positivity)
  intro i hi
  have := h.sep.groups.nonempty hi
  rw [Groups.block_mul (Groups.diag_mul hf hd),Groups.block_mul hf]
  apply (norm_mul_le ..).trans
  apply (mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul (hu _ hx _ ht i hi).2 (rect_le (I := T.G.part i) Z) (norm_nonneg _) (exp_pos _).le))
    (h.osc_block hs hp hx ht i) (norm_nonneg _) (by positivity)).trans
  rw [mul_right_comm,← exp_add]
  exact le_of_eq (by congr 2;field_simp;ring)

theorem comparison_deriv (he : 0 < T.ε) (hx : x ∈ Icc T.c T.b) (ht : t ∈ Icc T.c T.b) :
    HasDerivWithinAt (T.comparison x) (T.linked x t (T.defect t)) (Icc T.c T.b) t := by
  have h₁ := Green.deriv_reverse h.cont hx ht T.ε
  have h₂ := ((h.mix_deriv hs hp ht).const_smul T.ε).const_add (1 : Mat n)
  have h₃ := h.osc_deriv hp hx ht
  convert (h₁.mul h₂).mul h₃ using 1 <;> try rfl
  rw [linked,← h.defect_eq he ht hs hp]
  simp only [Pi.mul_apply,Pi.smul_apply,mul_add,add_mul,mul_neg,neg_smul,neg_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_add,inv_smul_smul₀ he.ne',smul_inv_smul₀ he.ne']
  abel


def phaseErr (n : ℕ) (M L F H δ D : ℝ) :=
  linkCost n F L D * defectCost n M F H δ * |L| + mixCost n M F δ +
    linkCost n F L D * mixCost n M F δ

omit h hs hp in
theorem phaseErr_nn (n : ℕ) (M L F H D : ℝ) (hd : 0 < δ) : 0 ≤ phaseErr n M L F H δ D := by
  unfold phaseErr
  have := linkCost_pos n F L D
  have := defect_nn n M F H hd
  have := mixCost_nn n M F hd
  positivity

theorem phase_error (he : positiveTime T.ε) (hx : x ∈ Icc T.c T.b)
    (hu : bands T.G T.A T.V T.c T.b T.ε (D*T.ε)) :
    ‖T.H x * (T.phase x)⁻¹ - 1‖ ≤ phaseErr n M L F H₀ δ D * T.ε := by
  let k := linkCost n F L D
  let d := defectCost n M F H₀ δ
  have hd : 0 ≤ d := defect_nn n M F H₀ hs.1
  have hk : 0 < k := linkCost_pos ..
  have hi : Icc x T.b ⊆ Icc T.c T.b := Icc_subset_Icc_left hx.1
  have hh : ‖T.comparison x T.b - T.comparison x x‖ ≤ k * (d*T.ε) * ‖T.b-x‖ := by
    refine (convex_Icc x T.b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => T.linked x t (T.defect t))
      (fun t ht => (h.comparison_deriv hs hp he.1 hx (hi ht)).mono hi) ?_
      (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2)
    intro t ht
    exact (h.link_bound hs hp he.1 hx ht hu (T.defect_diag t)).trans
      (mul_le_mul_of_nonneg_left (h.defect_bound he (hi ht) hs hp) hk.le)
  have hl : ‖T.b-x‖ ≤ |L| := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
    exact ((sub_le_sub_left hx.1 _).trans h.sep.length').trans (le_abs_self _)
  have hb := right_mem_Icc.mpr hx.2
  have h₁ := (h.mix_bound hs hp hx).1
  have h₂ := (h.link_bound hs hp he.1 hx hb hu (T.mix_diag T.b)).trans
    (mul_le_mul_of_nonneg_left (h.mix_bound hs hp (hi hb)).1 hk.le)
  have he' := he.1
  have h₃ := hh.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hf : T.H x * (T.phase x)⁻¹ - 1 =
      T.comparison x T.b - T.comparison x x + T.ε • T.mix x -
        T.ε • T.linked x T.b (T.mix T.b) := by
    rw [h.final_comparison hx,T.initial_comparison]
    abel
  rw [hf]
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add h₃ ?_)) ?_).trans
    (le_of_eq (show k * (d*T.ε) * |L| + T.ε*mixCost n M F δ +
      T.ε*(k*mixCost n M F δ) = _ by unfold k d phaseErr;ring))
  · rw [norm_smul,Real.norm_of_nonneg he'.le];exact mul_le_mul_of_nonneg_left h₁ he'.le
  rw [norm_smul,Real.norm_of_nonneg he'.le];exact mul_le_mul_of_nonneg_left h₂ he'.le

end data
end Terminal
end Crossing

