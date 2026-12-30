module

public import Proofs.CoarseNorm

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
variable {M₁ : ℝ}

def tiny (ε : ℝ) := exp (-1/ε)

theorem tiny_pos (ε : ℝ) : 0 < tiny ε := exp_pos _

namespace Terminal

def shifted (T : Terminal n) (Z : Mat n) (x : ℝ) := U T.A T.ε x T.b * Z
def multiplier (T : Terminal n) (Z : Mat n) := (T.Ux T.b)⁻¹ * Z
def enlarged (T : Terminal n) (W : ℕ → ℝ) (i : ℕ) := (1+tiny T.ε)^(T.G.q i) * W i

theorem shifted_final (T : Terminal n) (Z : Mat n) : T.shifted Z T.b = Z := by
  rw [shifted,U_aa,one_mul]

namespace data
variable (h : T.data M₁ L g F H₀)
include h

theorem right_mul (hx : x ∈ Icc T.a T.b) (Z : Mat n) :
    T.shifted Z x = T.Ux x * T.multiplier Z := by
  have hv := int_of_Icc h.sep.ab h.sep.int
  have h₁ : (T.Ux T.b)⁻¹ = U T.A T.ε T.a T.b :=
    Matrix.inv_eq_right_inv (U_mul_reverse h.sep.ab hv left_mem_uIcc right_mem_uIcc _)
  rw [shifted,multiplier,h₁,← Matrix.mul_assoc,Ux,U_compose h.sep.ab hv right_mem_uIcc
    left_mem_uIcc (iw hx)]

theorem multiplier_bound (he : 0 < T.ε) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (ha : admissible m s M L ρ T.a T.b T.A)
    (hz : ‖Z - T.Ux T.b‖ ≤ exp (-(2*M*L+1)/T.ε)) :
    ‖T.multiplier Z - 1‖ ≤ tiny T.ε := by
  have hb := right_mem_Icc.mpr h.sep.ab
  have hc := left_mem_Icc.mpr h.sep.ab
  have hu := coarse_U he hm ha.int ha.2.2.1.bound ha.2.1 hb hc
  rw [show T.multiplier Z - 1 = (T.Ux T.b)⁻¹ * (Z-T.Ux T.b) by
    rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.invertUx hb))];rfl,
    Ux,unperturbed_eq ha.2.2.1.continuous hc hb]
  apply (norm_mul_le ..).trans
  apply (mul_le_mul hu hz (norm_nonneg _) (exp_pos _).le).trans
  rw [tiny,←exp_add,←add_div]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [mul_nonneg hm hl]) he.le)

theorem shifted_bound (he : 0 < T.ε) (hm : 0 ≤ M)
    (ha : admissible m s M L ρ T.a T.b T.A)
    (hz : ‖Z-T.Ux T.b‖ ≤ exp (-(2*M*L+1)/T.ε)) (hx : x ∈ Icc T.a T.b) :
    ‖T.shifted Z x * (T.Ux x)⁻¹ - 1‖ ≤ tiny T.ε := by
  have hb := right_mem_Icc.mpr h.sep.ab
  have hc := left_mem_Icc.mpr h.sep.ab
  have hu := coarse_U he hm ha.int ha.2.2.1.bound ha.2.1 hb hx
  have hv := coarse_U he hm ha.int ha.2.2.1.bound ha.2.1 hx hc
  have h₁ : T.shifted Z x * (T.Ux x)⁻¹ - 1 =
      U T.A T.ε x T.b * (Z-T.Ux T.b) * (T.Ux x)⁻¹ := by
    rw [mul_sub,sub_mul,shifted,show U T.A T.ε x T.b * T.Ux T.b = T.Ux x from
      U_compose h.sep.ab (int_of_Icc ha.1 ha.int) left_mem_uIcc right_mem_uIcc (iw hx) _,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.invertUx hx))]
  rw [h₁, Ux,Ux,unperturbed_eq ha.2.2.1.continuous hc hx]
  apply (norm_mul_le ..).trans
  apply (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul hu hz (norm_nonneg _) (exp_pos _).le))
    hv (norm_nonneg _) (by positivity)).trans
  rw [tiny,←exp_add,←exp_add]
  exact le_of_eq (congrArg exp (by ring))


theorem multiplier_det (hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε) (ht : tiny T.ε ≤ 1/2) :
    (T.multiplier Z).det ≠ 0 := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  simpa only [add_sub_cancel] using (invSmall (hz.trans ht)).1

theorem shifted_det (hz : (T.multiplier Z).det ≠ 0) (hx : x ∈ Icc T.a T.b) :
    (T.shifted Z x).det ≠ 0 := by
  rw [h.right_mul hx]
  exact det_prod (h.invertUx hx) hz

theorem multiplier_norm (hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε) :
    ‖T.multiplier Z‖ ≤ 1 + tiny T.ε := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one,add_comm];gcongr)

theorem enlarged_cap (hz : ‖T.multiplier Z - 1‖ ≤ tiny T.ε) (hw : T.majorizes W) :
    T.G.cuts fun i => vol (T.G.q i) (T.shifted Z T.c) ≤ T.enlarged W i := by
  intro i hi
  rw [h.right_mul ⟨h.sep.ac,h.sep.cb.le⟩,enlarged,mul_comm]
  exact (vol_mul_le ..).trans (mul_le_mul (hw i hi)
    ((vol_le_pow _ (T.G.q_le i)).trans (pow_le_pow_left₀ (norm_nonneg _) (h.multiplier_norm hz) _))
      (norm_nonneg _) (h.Wpos hw hi).le)

end data
end Terminal
end Crossing

