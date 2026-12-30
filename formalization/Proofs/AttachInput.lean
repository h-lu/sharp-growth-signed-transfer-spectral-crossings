module

public import Proofs.InputApprox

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

namespace Attach

def bridge (Z : Mat n) (a x : ℝ) := 1 + (x-(a-1)) • (Z-1)

def start (A : Path n) (Z : Mat n) (ε a x : ℝ) :=
  if x < a then ε • ((Z-1) * (bridge Z a x)⁻¹) else A x

theorem orig (A : Path n) (Z : Mat n) (ε a : ℝ) (hx : a ≤ x) :
    start A Z ε a x = A x := ite_eq_right hx.not_gt

theorem nonsing [NeZero n] (hz : ‖Z-1‖ ≤ 1/2) (hx : x ∈ Icc (a-1) a) :
    (bridge Z a x).det ≠ 0 := by
  apply (invSmall _).1
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hx.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hx.2])).trans hz

theorem cont (Z : Mat n) (a : ℝ) : ContDiff ℝ 1 (bridge Z a) := by
  unfold bridge
  fun_prop

theorem before [NeZero n] (hz : ‖Z-1‖ ≤ 1/2) (A : Path n) (ε a : ℝ) :
    IntegrableOn (start A Z ε a) (Icc (a-1) a) := by
  have h : ContinuousOn (fun t => ε • ((Z-1) * (bridge Z a t)⁻¹)) (Icc (a-1) a) :=
    (continuousOn_const.mul (continuous_inverse (cont Z a).continuous.continuousOn
      (fun _ hx => nonsing hz hx))).const_smul ε
  apply h.integrableOn_Icc.congr
  filter_upwards [ae_interior] with y hy
  exact (ite_eq_left hy.2).symm

theorem after (ha : IntegrableOn A (Icc a b)) (Z : Mat n) (ε : ℝ) :
    IntegrableOn (start A Z ε a) (Icc a b) :=
  ha.congr_fun (fun _ hx => (orig _ _ _ _ hx.1).symm) measurableSet_Icc

theorem total [NeZero n] (hz : ‖Z-1‖ ≤ 1/2) (hab : a ≤ b) (ha : IntegrableOn A (Icc a b))
    (ε : ℝ) : IntegrableOn (start A Z ε a) (Icc (a-1) b) := by
  rw [← Icc_union_Icc_eq_Icc (by linarith : a-1 ≤ a) hab]
  exact (before hz A _ _).union (after ha Z _)

theorem first [NeZero n] (hz : ‖Z-1‖ ≤ 1/2) (he : 0 < ε) (A : Path n) (a : ℝ) :
    U (start A Z ε a) ε a (a-1) = Z := by
  have hab : a-1 ≤ a := by linarith
  have hi := int_of_Icc hab (before hz A ε a)
  have h : Evolves (start A Z ε a) ε (a-1) a (bridge Z a) := by
    refine ⟨(cont Z a).contDiffOn.absolutelyContinuousOnInterval,?_⟩
    filter_upwards [ae_interior] with t ht
    have hd := (((hasDerivAt_id' t).sub_const (a-1)).smul_const (Z-1)).const_add (1 : Mat n)
    rw [start,ite_eq_left ht.2,Matrix.smul_mul,inv_smul_smul₀ he.ne',
      Matrix.nonsing_inv_mul_cancel_right _ _
      (isUnit_iff_ne_zero.mpr (nonsing hz (Ioo_subset_Icc_self ht)))]
    simpa only [one_smul] using! hd
  have hu := h.unique (evolves_U hab hi left_mem_uIcc ε) hab hi left_mem_uIcc
    (by simp [bridge,U_aa]) right_mem_uIcc
  simpa [bridge] using hu.symm


theorem evolved [NeZero n] (hz : ‖Z-1‖ ≤ 1/2) (he : 0 < ε) (ha : IntegrableOn A (Icc a b))
    (hx : x ∈ Icc a b) : U (start A Z ε a) ε x (a-1) = U A ε x a * Z := by
  have hab := hx.1.trans hx.2
  have h₁ : a-1 ≤ a := by linarith
  have h₂ := h₁.trans hab
  have hi := int_of_Icc h₂ (total hz hab ha ε)
  have hi' := int_of_Icc hab (after ha Z ε)
  have hu := evolves_U hab (int_of_Icc hab ha) left_mem_uIcc ε
  have hh : Evolves (start A Z ε a) ε a b (fun y => U A ε y a) := by
    refine ⟨hu.1,?_⟩
    filter_upwards [hu.2,ae_interior] with y h hy
    rwa [orig A _ _ _ hy.1.le]
  have hm := hh.unique (evolves_U hab hi' left_mem_uIcc ε) hab hi' left_mem_uIcc
    (by simp [U_aa]) (iw hx)
  rw [← U_compose h₂ hi left_mem_uIcc (iw (show a ∈ Icc (a-1) b from ⟨h₁,hab⟩))
    (iw (show x ∈ Icc (a-1) b from ⟨h₁.trans hx.1,hx.2⟩)),first hz he]
  exact congrArg (· * Z) hm.symm

end Attach

namespace Terminal

def expanded (T : Terminal n) (Z : Mat n) : Terminal n :=
  {T with a := T.a - 1, A := Attach.start T.A (T.multiplier Z) T.ε T.a}

namespace data
variable (h : T.data M L g F H₀)
include h

theorem expanded_eq (Z : Mat n) :
    EqOn (T.expanded Z).A T.A (Icc T.c T.b) :=
  fun _ hx => Attach.orig _ _ _ _ (h.sep.ac.trans hx.1)

theorem expanded_U (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ 1/2)
    (hx : x ∈ Icc T.a T.b) : (T.expanded Z).Ux x = T.shifted Z x := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  rw [h.right_mul hx]
  exact Attach.evolved hz he h.sep.int hx

theorem expanded_b (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ 1/2) :
    (T.expanded Z).Ux T.b = Z :=
  (h.expanded_U he hz (right_mem_Icc.mpr h.sep.ab)).trans (T.shifted_final Z)

end data
end Terminal
end Crossing

