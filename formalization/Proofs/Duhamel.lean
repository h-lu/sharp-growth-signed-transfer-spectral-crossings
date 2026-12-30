module

public import Proofs.FactorIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

namespace Green
open Real BlockFlows
variable {B Y Z : Path n} {u v : Fin n} {R : ℝ}

theorem deriv_reverse (hc : ContinuousOn A (Icc c b))
    (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) (ε : ℝ) :
    HasDerivWithinAt (fun y => U A ε t y) ((-ε⁻¹) • (U A ε t x * A x)) (Icc c b) x := by
  have hcb := ht.1.trans ht.2
  have hi := cont_int hc hcb
  have hu := (deriv_U hcb (A := dual A) hc.star.neg ht hx ε).star
  have he (y) (hy : y ∈ Icc c b) : star (U (dual A) ε y t) = U A ε t y :=
    backward_eq hcb hi (iw ht) (iw hy) ε
  have hd := hu.congr (f₁ := fun y => U A ε t y) (fun y hy => (he _ hy).symm) (he _ hx).symm
  rw [star_smul,star_trivial,star_mul,he x hx] at hd
  simpa only [dual,star_neg,star_star,mul_neg,smul_neg,neg_smul] using hd

theorem contU (hc : ContinuousOn A (Icc c b)) (ht : t ∈ Icc c b) (ε : ℝ) :
    ContinuousOn (fun y => U A ε y t) (Icc c b) :=
  fun _ hx => (deriv_U (ht.1.trans ht.2) hc ht hx ε).continuousWithinAt

theorem contR (hc : ContinuousOn A (Icc c b)) (ht : t ∈ Icc c b) (ε : ℝ) :
    ContinuousOn (fun y => U A ε t y) (Icc c b) :=
  fun _ hx => (deriv_reverse hc ht hx ε).continuousWithinAt

theorem int_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → E} (hc : ContinuousOn Y (Icc c b)) (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) :
    IntervalIntegrable Y volume t x :=
  (hc.mono (by exact uIcc_subset_Icc ht hx)).intervalIntegrable

theorem primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : ℝ → E} (hc : ContinuousOn Y (Icc c b)) (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) :
    HasDerivWithinAt (fun u => ∫ y in t..u, Y y) (Y x) (Icc c b) x := by
  have : Fact (x ∈ Icc c b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc c b) (int_sub hc ht hx)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)

def transported (A B : Path n) (ε x t : ℝ) : Mat n := U A ε x t * B t * U A ε t x

def response (A B : Path n) (ε t x : ℝ) : Mat n :=
  ∫ s in t..x, transported A B ε x s

theorem cont (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b))
    (hx : x ∈ Icc c b) (ε : ℝ) :
    ContinuousOn (transported A B ε x) (Icc c b) :=
  ((contR ha hx ε).mul hb).mul (contU ha hx ε)

theorem response_eq (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b))
    (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) (ε : ℝ) :
    response A B ε t x = U A ε x t * (∫ s in t..x, transported A B ε t s) * U A ε t x := by
  let L := ContinuousLinearMap.mulLeftRight ℝ (Mat n) (U A ε x t) (U A ε t x)
  change _ = L _
  rw [← L.intervalIntegral_comp_comm (int_sub (cont ha hb ht ε) ht hx)]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' := uIcc_subset_Icc ht hx hs
  dsimp only [L,ContinuousLinearMap.mulLeftRight_apply,transported]
  rw [← mul_assoc,← mul_assoc,product_flow ha hs' ht hx, mul_assoc _ (U A ε s t),product_flow ha hx ht hs']

theorem response_deriv (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b))
    (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) (ε : ℝ) :
    HasDerivWithinAt (response A B ε t)
      (ε⁻¹ • (A x * response A B ε t x - response A B ε t x * A x) + B x) (Icc c b) x := by
  have hd := ((deriv_U (ht.1.trans ht.2) ha ht hx ε).mul
    (primitive (cont ha hb ht ε) ht hx)).mul (deriv_reverse ha ht hx ε)
  refine HasDerivWithinAt.congr (f := _) ?_ (fun _ h => response_eq ha hb ht h ε)
    (response_eq ha hb ht hx ε)
  rw [response_eq ha hb ht hx ε]
  have he : U A ε x t * transported A B ε t x * U A ε t x = B x := by
    rw [transported,← mul_assoc,← mul_assoc,product_flow ha hx ht hx,U_aa,one_mul,
      mul_assoc,product_flow ha hx ht hx,U_aa,mul_one]
  convert hd using 1
  rw [add_mul,he]
  simp only [Pi.mul_apply,Matrix.smul_mul,Matrix.mul_smul,smul_sub,neg_smul,mul_neg,mul_assoc]
  abel


theorem response_sub (ha : ContinuousOn A (Icc c b)) (hy : ContinuousOn Y (Icc c b))
    (hz : ContinuousOn Z (Icc c b)) (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) (ε : ℝ) :
    response A (Y-Z) ε t x = response A Y ε t x - response A Z ε t x := by
  unfold response
  rw [← intervalIntegral.integral_sub (int_sub (cont ha hy hx ε) ht hx)
    (int_sub (cont ha hz hx ε) ht hx)]
  simp [transported,mul_sub,sub_mul]

theorem response_smooth (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b))
    (hcb : c < b) (ht : t ∈ Icc c b) (ε : ℝ) :
    ContDiffOn ℝ 1 (response A B ε t) (Icc c b) := by
  have hc : ContinuousOn (response A B ε t) (Icc c b) := fun _ hx =>
    (response_deriv ha hb ht hx ε).continuousWithinAt
  exact smooth_deriv_Icc hcb ((((ha.mul hc).sub (hc.mul ha)).const_smul (ε⁻¹)).add hb)
    (fun _ hx => response_deriv ha hb ht hx ε)

end Green
end Crossing
