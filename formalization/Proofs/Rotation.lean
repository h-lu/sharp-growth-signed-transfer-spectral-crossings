module

public import Proofs.Interaction
public import Proofs.Entire

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Interaction
open Volterra

variable {n j : ℕ} {A B : Path n} {a b t x ε : ℝ}

/-- Reindex compound matrices so the original Peano–Baker construction applies. -/
def enumerate (n j : ℕ) : Compound n j ≃ₐ[ℂ] Mat (Fintype.card (Index n j)) :=
  Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin _)

variable {G H : ℝ → Compound n j}

theorem enumerated_int (hG : IntervalIntegrable G volume a b) :
    IntervalIntegrable (enumerate n j ∘ G) volume a b :=
  intervalIntegrable_iff.mpr
    ((enumerate n j).toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integrableOn_comp
      hG.def')

def coeffRel (G : ℝ → Compound n j) (ε t : ℝ) (k : ℕ) (x : ℝ) :=
  (enumerate n j).symm (term (enumerate n j ∘ G) ε t k x)

theorem relative_series_of_ode (hab : a ≤ b) (hG : IntervalIntegrable G volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) (ζ : ℂ)
    (hH : AbsolutelyContinuousOnInterval H a b) (h0 : H t = 1)
    (hd : ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt H
      (ε⁻¹ • ((ζ • G u) * H u)) u) :
    HasSum (fun k => ζ^k • coeffRel G ε t k x) (H x) := by
  let e := enumerate n j
  let L := e.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hi := (enumerated_int hG).smul ζ
  have hh : Evolves (ζ • (e ∘ G)) ε a b (e ∘ H) := by
    refine ⟨L.lipschitzWith.comp_absolutelyContinuousOnInterval hH,?_⟩
    filter_upwards [hd] with u hu
    have hb := L.hasFDerivAt.comp_hasDerivAt u hu
    rw [map_smul] at hb
    change HasDerivAt (e ∘ H) (ε⁻¹ • e ((ζ • G u) * H u)) u at hb
    rw [map_mul,map_smul] at hb
    exact hb
  have he : U (ζ • (e ∘ G)) ε x t = e (H x) :=
    (evolves_U hab hi ht ε).unique hh hab hi ht
      (by rw [U_self hi ht,Function.comp_apply,h0,map_one]) hx
  have hs := U_series (enumerated_int hG) ht hx ε ζ
  rw [he] at hs
  have hl := hs.mapL e.symm.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  change HasSum (fun k => e.symm (ζ^k • term (e ∘ G) ε t k x)) (e.symm (e (H x))) at hl
  simpa only [map_smul,AlgEquiv.symm_apply_apply,coeffRel,e] using hl

def fullCoeff (A B : Path n) (ε : ℝ) (j : ℕ) (t : ℝ) (k : ℕ) (x : ℝ) :=
  forward B ε j t x * coeffRel (generator A B ε j t) ε t k x

theorem full_series (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b)
    (ε : ℝ) (j : ℕ) (ζ : ℂ) :
    HasSum (fun k => ζ^k • fullCoeff A B ε j t k x) (wedge j (U (interp A B ζ) ε x t)) := by
  have hs := (relative_series_of_ode hab (generator_int hab hA hB ht ε j) ht hx ε ζ
    (relative_ac hab hA hB ht ε j ζ) (relative_anchor hab hA hB ht ε j ζ)
    (relative_deriv hab hA hB ht ε j ζ)).mul_left (forward B ε j t x)
  simp only [relative,← Matrix.mul_assoc,forward_reverse hab hB ht hx,Matrix.one_mul,
    mul_smul_comm] at hs
  exact hs


theorem fullCoeff_zero (A B : Path n) (ε : ℝ) (j : ℕ) (t x : ℝ) :
    fullCoeff A B ε j t 0 x = forward B ε j t x := by
  rw [fullCoeff,coeffRel,term]
  simp [forward]

theorem fullCoeff_step (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (hB : IntervalIntegrable B volume a b) (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b)
    (ε : ℝ) (j k : ℕ) :
    fullCoeff A B ε j t (k+1) x =
      ε⁻¹ • (∫ u in t..x, forward B ε j u x * additive j (A u - B u) *
        fullCoeff A B ε j t k u) := by
  let G := generator A B ε j t
  let e := enumerate n j
  let L := (ContinuousLinearMap.mul ℝ (Compound n j) (forward B ε j t x)).comp
    (e.symm.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  let Y := term (e ∘ G) ε t k
  have hi := enumerated_int (generator_int hab hA hB ht ε j)
  have hi' : IntervalIntegrable (fun u => e (G u) * Y u) volume t x :=
    (hi.mul_continuousOn (term_cont hi ht ε k)).mono_set (uIcc_subset_uIcc ht hx)
  rw [fullCoeff,coeffRel,term]
  change L (ε⁻¹ • (∫ u in t..x, e (G u) * Y u)) = _
  rw [map_smul,← L.intervalIntegral_comp_comm hi']
  apply congrArg (ε⁻¹ • ·)
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' := uIcc_subset_uIcc ht hx hu
  have he : forward B ε j t x * reverse B ε j t u = wedge j (U B ε x u) := by
    rw [forward,reverse,backward_eq hab hB ht hu',← wedge_mul,U_compose hab hB hu' ht hx]
  change forward B ε j t x * e.symm (e (G u) * Y u) = _
  rw [map_mul,AlgEquiv.symm_apply_apply]
  unfold G generator
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc
    (_ * additive _ _) _ _]
  rfl

end Interaction
end Crossing
