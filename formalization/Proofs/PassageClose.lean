module

public import Proofs.MovingEnds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace ExpScale
open Tail Whole
variable {ι : Type} {S : ExpScale ι} {a : ι → ℝ} {A : ι → Path n} {P : ι → Passage n k}

variable {L X : ι → ℝ → ℝ}

theorem flight_close [NeZero n] (hd : S.diverges)
    (hL : S.grows 2 a L) (hl : ∀ z, L z (a z) = S.size z)
    (hX : S.grows 2 a X) (hx : 0 < x₀) (hs : 0 < σ)
    (hσ : ∀ᶠ z in S.along, (P z).σ = σ) (hu : ∀ᶠ z in S.along, X z (a z) ∈ Icc x₀ b)
    (hp : ∀ᶠ z in S.along, (P z).bounded M g) :
    S.close 2 a (fun z t => (P z).exact (L z t) (X z t))
      (fun z t => (P z).model (L z t) (X z t)) := by
  obtain ⟨K,_,hK⟩ := control_box n k (max M |σ|)
  have hc := (hp.and hσ).mono fun z hz => hK _ (hz.1.mem hz.2)
  have hm := middle_close hd hL hl hX hx hs hσ (hu.mono fun _ h => h.1) hc
  let u := fun z t => L z t * (X z t)^2 / 2
  let w := fun z t => -L z t / 2
  have hg : S.grows 2 a u := by
    simp only [u,div_eq_mul_inv]
    exact (hL.mul (hX.pow 2)).mul (grows.const _ _ (S.constant _))
  have hw : S.grows 2 a w := by
    have he : w = (fun z t => L z t * (-1/2)) := by funext z t;unfold w;ring
    rw [he]
    exact hL.mul (grows.const _ _ (S.constant _))
  have hD := hp.mono (fun z hz => hz.1.2.2.2.1)
  have h₁ : ∀ᶠ z in S.along, |u z (a z)| ≤ b^2/2 * S.size z := by
    filter_upwards [S.one,hu] with z h hz
    have hl' := zero_le_one.trans h
    have hw' := hx.le.trans hz.1
    unfold u
    rw [hl,abs_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ hw' hz.2 2
    linarith [mul_le_mul_of_nonneg_left hh hl']
  have h₂ : ∀ᶠ z in S.along, |w z (a z)| ≤ (1/2)*S.size z := by
    filter_upwards [S.one] with z h
    unfold w
    rw [hl,abs_of_nonpos (by linarith)]
    linarith
  have hr := (hg.comp (free_grows hD h₁)).close
  have ht := (hw.comp (free_grows hD h₂)).close
  apply ((hr.mul hd hm).mul hd ht).local_eq
  filter_upwards [hL.1,S.one,hp] with z hz ho hp'
  have hv : 0 < L z (a z) := (hl z).symm ▸ zero_lt_one.trans_le ho
  filter_upwards [hz.continuousAt.eventually (lt_mem_nhds hv)] with t ht'
  exact Passage.exact_eq hp'.2.2.2 ht' _

theorem inverse_flight (S : ExpScale ι) {x : ι → ℝ}
    (hb : 1 < b) (hx : 0 < x₀) (hs : 0 < σ)
    (hσ : ∀ᶠ z in S.along, (P z).σ = σ) (hu : ∀ᶠ z in S.along, x z ∈ Icc x₀ b)
    (hp : ∀ᶠ z in S.along, (P z).bounded M g) (hd : S.diverges) :
    S.moderate (fun z => ((P z).exact (S.size z) (x z))⁻¹) := by
  obtain ⟨C,hC,hr⟩ := Passage.regular_A n k M g hb hs
  have hb' : 0 < b+1 := by linarith
  refine ⟨C*(b+1),by positivity,?_⟩
  filter_upwards [hd.eventually (eventually_gt_atTop 1),hσ,hu,hp] with z hz hσ' hx' hp'
  have he : positiveTime (1/S.size z) := ⟨by have := zero_lt_one.trans hz;positivity,
    (div_lt_iff₀ (zero_lt_one.trans hz)).mpr (by linarith)⟩
  have hh := hr _ hp' hσ' _ he
  have hm (t : ℝ) (ht : t ∈ Icc (-1) b) : ‖(P z).A (1/S.size z) t‖ ≤ C := by
    simpa only [iteratedDerivWithin_zero] using hh.2.1 0 le_rfl t ht
  rw [Passage.exact,Whole.inv ((P z).cont_A _)]
  have hh' : x z ∈ Icc (-1:ℝ) b := ⟨by linarith [hx'.1],hx'.2⟩
  apply (coarse_U he.1 hC.le ((P z).cont_A _).integrableOn_Icc hm
    (show b-(-1) ≤ b+1 by linarith) hh' (left_mem_Icc.mpr (by linarith))).trans
  rw [div_div_eq_mul_div,div_one]

end ExpScale
end Crossing

