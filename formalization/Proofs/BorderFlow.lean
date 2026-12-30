module

public import Proofs.Border
public import Proofs.SmoothBounds
public import Proofs.ClassicalFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem cs.map {n m k : ℕ} {F : Path n} {s M a b : ℝ}
    (hf : cs k s M a b F) (hab : a < b) (L : Mat n →L[ℝ] Mat m) :
    cs k s (‖L‖*M) a b (L ∘ F) := by
  have hjet (j : ℕ) (hj : j ≤ k) (x) (hx : x ∈ Icc a b) :
      iteratedDerivWithin j (L ∘ F) (Icc a b) x =
      L (iteratedDerivWithin j F (Icc a b) x) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDerivWithin_eq_iteratedFDerivWithin,
      L.iteratedFDerivWithin_comp_left (hf.1 _ hx) (uniqueDiffOn_Icc hab) hx
        (i := j) (by exact_mod_cast hj)]
    rfl
  refine ⟨L.contDiff.comp_contDiffOn hf.1,?_,?_⟩
  · intro j hj x hx
    rw [hjet _ hj _ hx]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.2.1 j hj x hx) (norm_nonneg _))
  · intro x hx y hy
    rw [hjet _ le_rfl _ hx,hjet _ le_rfl _ hy,← map_sub,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.2.2 x hx y hy) (norm_nonneg _))

theorem regular.map {n m : ℕ} {F : Path n} {s M a b : ℝ}
    (hf : regular s M a b F) (hab : a < b) (L : Mat n →L[ℝ] Mat m) :
    regular s (‖L‖*M) a b (L ∘ F) := by
  unfold regular at *
  split_ifs at * <;> exact cs.map hf hab L

namespace Border
open Matrix
variable {n j m : ℕ} {A B : Mat n} {z w : ℂ} {v : Vec n}
  {F : Path n} {ε s ρ M L a b x r : ℝ}

theorem enlarge_mul (z w : ℂ) (A B : Mat n) :
    enlarge z A * enlarge w B = enlarge (z*w) (A * B) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [enlarge,Matrix.mul_apply,Fin.sum_univ_succ]

theorem enlarge_one (n : ℕ) : enlarge 1 (1 : Mat n) = 1 := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [enlarge,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

def place (n : ℕ) : Mat n →L[ℝ] Mat (n+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := enlarge 0
    map_add' := by
      intro A B
      ext i j : 1
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [enlarge]
    map_smul' := by
      intro r A
      ext i j : 1
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [enlarge] }

theorem enlarge_eq (r : ℝ) (A : Mat n) :
    enlarge r A = r • enlarge 1 (0 : Mat n) + place n A := by
  change _ = _ + enlarge 0 A
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [enlarge]

def extend (r : ℝ) (F : Path n) : Path (n+1) := fun t => enlarge r (F t)

theorem extend_eq (r : ℝ) (F : Path n) :
    extend r F = (fun _ => r • enlarge 1 (0 : Mat n)) + place n ∘ F :=
  funext (fun _ => enlarge_eq r _)

theorem extend_real (r : ℝ) (h : realMat A) : realMat (enlarge r A) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [enlarge,h _ _]

theorem extend_cont (r : ℝ) (h : ContinuousOn F (Icc a b)) : ContinuousOn (extend r F) (Icc a b) := by
  rw [extend_eq]
  exact continuousOn_const.add ((place n).continuous.comp_continuousOn h)


theorem extend_U (r : ℝ) (hab : a ≤ b) (hf : ContinuousOn F (Icc a b)) (hx : x ∈ Icc a b)
    (ε : ℝ) : U (extend r F) ε x a = enlarge (Real.exp (r*(x-a)/ε)) (U F ε x a) := by
  let e := fun t => Real.exp (r*(t-a)/ε)
  let H := enlarge 1 (0 : Mat n)
  let Y := fun t => e t • H + place n (U F ε t a)
  have hi := int_of_Icc hab hf.integrableOn_Icc
  have hu := evolves_U hab hi left_mem_uIcc ε
  have hy : Evolves (extend r F) ε a b Y := by
    constructor
    · have hc : ContDiff ℝ 1 (fun t => e t • H) := by unfold e;fun_prop
      exact (ac_smooth hc LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).add
        ((place n).lipschitzWith.comp_absolutelyContinuousOnInterval hu.1)
    · filter_upwards [hu.2] with t ht
      have he : HasDerivAt e (ε⁻¹ * (r * e t)) t := by
        convert ((((hasDerivAt_id' t).sub_const a).const_mul r).div_const ε).exp using 1
        unfold e; ring
      have hder := (he.smul_const H).add ((place n).hasFDerivAt.comp_hasDerivAt t ht)
      have hY : Y t = enlarge (e t) (U F ε t a) := (enlarge_eq (e t) _).symm
      rw [hY,extend,enlarge_mul,← Complex.ofReal_mul,enlarge_eq,smul_add,smul_smul]
      rw [map_smul] at hder
      exact hder
  have hA := int_of_Icc hab (extend_cont r hf).integrableOn_Icc
  refine ((evolves_U hab hA left_mem_uIcc ε).unique hy hab hA left_mem_uIcc ?_
    (by rwa [uIcc_of_le hab])).trans (enlarge_eq (e x) _).symm
  have he : Y a = enlarge (e a) (U F ε a a) := (enlarge_eq _ _).symm
  rw [he,U_aa,U_aa]
  simp [e,enlarge_one]

theorem extend_S_high (hr : ∀ t ∈ Icc a b, ‖F t‖ ≤ r) (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hj : j ≤ n) :
    S (extend r F) (j+1) b a = (b-a)*r + S F j b a := by
  have he : EqOn (fun t => sigma (j+1) (extend r F t)) (fun t => r + sigma j (F t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => enlarge_high (F t) hj (z := (r:ℂ)) (hr _ ht)
  have hi : IntervalIntegrable (fun t => sigma j (F t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((continuous_sigma _ _).comp_continuousOn hc).integrableOn_Icc)
  rw [S,intervalIntegral.integral_congr he,intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,S]

theorem extend_S_low (hr : ∀ t ∈ Icc a b, r ≤ -‖F t‖) (hab : a ≤ b) (hj : j ≤ n) :
    S (extend r F) j b a = S F j b a := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun t ht => enlarge_low (F t) hj (z := (r:ℂ)) (hr _ ht)

end Border
end Crossing
