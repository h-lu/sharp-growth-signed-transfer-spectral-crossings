module

public import Proofs.ScaledArgument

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

theorem moving_arg (hL : S.grows 2 a L) (hl : ∀ z, L z (a z) = S.size z)
    (hX : S.grows 2 a X) (hσ : ∀ᶠ z in S.along, (P z).σ = σ) :
    S.grows 2 a (fun z t => (P z).arg (L z t) (X z t)) := by
  have h : S.moderate (fun z => (P z).σ⁻¹) :=
    (S.constant σ⁻¹).congr (hσ.mono fun z hz => congrArg Inv.inv hz.symm)
  simp only [Passage.arg,div_eq_mul_inv]
  exact hX.mul ((hL.sqrt_size hl).mul (grows.const _ _ h))

theorem pos_arg (hl : ∀ z, L z (a z) = S.size z)
    (hx : 0 < x₀) (hs : 0 < σ) (hσ : ∀ᶠ z in S.along, (P z).σ = σ)
    (hX : ∀ᶠ z in S.along, x₀ ≤ X z (a z)) :
    (∀ᶠ z in S.along, 0 ≤ (P z).arg (L z (a z)) (X z (a z))) ∧
    S.fast (fun z => decay ((P z).arg (L z (a z)) (X z (a z)))) := by
  constructor
  · filter_upwards [hσ,hX] with z hz hw
    rw [Passage.arg,hz]
    exact mul_nonneg (hx.le.trans hw) (by positivity)
  apply decay_fast S (div_pos hx hs)
  filter_upwards [hσ,hX] with z hz hw
  rw [Passage.arg,hz,hl,div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ √(S.size z)/σ)).trans (le_abs_self _)

theorem neg_arg (hl : ∀ z, L z (a z) = S.size z)
    (hs : 0 < σ) (hσ : ∀ᶠ z in S.along, (P z).σ = σ) :
    (∀ᶠ z in S.along, (P z).arg (L z (a z)) (-1) ≤ 0) ∧
    S.fast (fun z => decay ((P z).arg (L z (a z)) (-1))) := by
  constructor
  · filter_upwards [hσ] with z hz
    rw [Passage.arg,hz,neg_one_mul]
    exact neg_nonpos.mpr (by positivity)
  apply decay_fast S (inv_pos.mpr hs)
  filter_upwards [hσ] with z hz
  rw [Passage.arg,hz,hl,neg_one_mul,abs_neg,← div_eq_inv_mul]
  exact le_abs_self _

theorem middle_close [NeZero n] (hd : S.diverges) (hL : S.grows 2 a L)
    (hl : ∀ z, L z (a z) = S.size z) (hX : S.grows 2 a X) (hx : 0 < x₀) (hs : 0 < σ)
    (hσ : ∀ᶠ z in S.along, (P z).σ = σ) (hu : ∀ᶠ z in S.along, x₀ ≤ X z (a z))
    (hc : ∀ᶠ z in S.along, smoothControl (P z).central K) :
    S.close 2 a (fun z t => U (P z).central 1 ((P z).arg (L z t) (X z t))
      ((P z).arg (L z t) (-1))) (fun z _ => (P z).connector) := by
  obtain ⟨h₁,h₂⟩ := pos_arg hl hx hs hσ hu
  obtain ⟨h₃,h₄⟩ := neg_arg hl hs hσ
  have hr := close.comp hd (moving_arg hL hl hX hσ) (direct_rapid hd h₂ hc h₁)
  have ht := close.comp hd (moving_arg hL hl (grows.const _ _ (S.constant (-1:ℝ))) hσ)
    (reverse_rapid hd h₄ hc h₃)
  have h := hr.mul hd ht
  have he : (fun z t => U (P z).central 1 ((P z).arg (L z t) (X z t))
      ((P z).arg (L z t) (-1))) =
      (fun z t => U (P z).central 1 ((P z).arg (L z t) (X z t)) 0 *
        U (P z).central 1 0 ((P z).arg (L z t) (-1))) :=
    funext fun z => funext fun t => (chain (P z).central_cont _ _ _ _).symm
  rw [he]
  have he' : (fun z (_ : ℝ) => (P z).connector) =ᶠ[S.along]
      fun z (_ : ℝ) => total (P z).central :=
    hc.mono fun _ hz => funext fun _ => Passage.connector_eq hz.1
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_⟩
    · exact Eventually.of_forall fun _ => contDiffAt_const
    intro j hj
    apply (h.1.2 j hj).congr
    filter_upwards [he'] with z hz
    exact congrArg (fun f => iteratedDeriv j f (a z)) hz.symm
  apply h.2.eq
  filter_upwards [he'] with z hz
  exact congrArg (fun f => fun t => U (P z).central 1 ((P z).arg (L z t) (X z t)) 0 *
    U (P z).central 1 0 ((P z).arg (L z t) (-1)) - f t) hz.symm

end ExpScale
end Crossing

