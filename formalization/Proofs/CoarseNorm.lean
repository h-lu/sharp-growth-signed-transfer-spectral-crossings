module

public import Proofs.ExactReturn
public import Proofs.Real
public import Proofs.Upper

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

theorem coarse_U (he : 0 < ε) (hm : 0 ≤ M) (hA : IntegrableOn A (Icc a b))
    (hM : ∀ y ∈ Icc a b, ‖A y‖ ≤ M) (hl : b-a ≤ L)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) : ‖U A ε x t‖ ≤ exp (M*L/ε) := by
  have hab := ht.1.trans ht.2
  apply norm_matrix_bound _ (exp_pos _).le
  intro v
  change ‖act _ v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv,act_zero,norm_zero,mul_zero]
  have ha := (abs_le.mp (level_bound hab hA ht hv he hM ht hx)).2
  have hu := norm_pos_iff.mpr (act_U_ne hab hA ht hx hv ε)
  have hV := norm_pos_iff.mpr hv
  rw [level,level,radius,radius,U_aa,act_one] at ha
  rw [← log_le_log_iff hu (mul_pos (exp_pos _) hV), log_mul (exp_pos _).ne' hV.ne',
    log_exp, ← sub_le_iff_le_add,le_div_iff₀ he]
  have hc : |x-t| ≤ L := abs_le.mpr ⟨by linarith [ht.2,hx.1],by linarith [ht.1,hx.2]⟩
  exact (le_of_eq (by ring)).trans (ha.trans (mul_le_mul_of_nonneg_left hc hm))

theorem coarse_truncation (hp : parameters n m s M L ρ) (he : 0 < ε)
    (ha : admissible m s M L ρ a b A) {P : Mesh} {d : ℝ}
    (hh : degreesBound P A ε a b (3*M*L+1) C₁ d) :
    ‖truncOne P A ε (longDegree C₁ ε) b a - U A ε b a‖ ≤ exp (-(2*M*L+1)/ε) := by
  have hl := left_mem_Icc.mpr ha.1
  have hr := right_mem_Icc.mpr ha.1
  have hu := coarse_U he hp.bounds.1 ha.int ha.2.2.1.bound ha.2.1 hl hr
  apply norm_matrix_bound _ (exp_pos _).le
  intro v
  change ‖applyVector v _‖ ≤ _
  rw [map_sub]
  apply (degree_one_error hh hp.pos hl hr v).trans
  apply (mul_le_mul_of_nonneg_left ((norm_act_le ..).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add]
  exact le_of_eq (by congr 2;ring)

theorem Mesh.budget.enlarge {P : Mesh} {d : ℝ} (hb : P.budget m L K d ε)
    (hd : 0 < d) (he : 0 < ε) (hc : K ≤ C) : P.budget m L C d ε := by
  unfold Mesh.budget at *
  split <;> rename_i h
  · rwa [ite_eq_left h] at hb
  rw [ite_eq_right h] at hb
  exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hd.le) he.le)

end Crossing

