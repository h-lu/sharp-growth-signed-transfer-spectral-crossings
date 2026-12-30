module

public import Proofs.TwoCoordinates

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

namespace Passage
variable {ω : ℝ}

theorem minorInput_star (P : Passage n k) : P.minorInput P.starIndex = P.w := rfl

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem sign_pair (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) (i j : Fin n) (hi : i.val = P.offset) (hj : j.val = P.offset+1) :
    0 < (P.w i).re ∧ (P.w j).re < 0 := by
  have hq := hp.q_pos hr.1
  have hf : P.offset + P.q < n := hp.band_fits le_rfl
  have hp' := hp.minor_prepared hd hm (le_refl _)
  have hn : P.alternation P.q ≠ 0 := by
    have hunit : ‖unit (P.alternation P.q)‖ = 1 := hp'.2.1
    intro he
    simp [unit,he] at hunit
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hn)
  let t : Fin (P.q+1) := ⟨1,by omega⟩
  have h0 : 0 < (P.deleteAt P.q 0).det.re := hd.trans_le (deleteAt_pos hf hq hm 0)
  have h1 : 0 < (P.deleteAt P.q 1).det.re := hd.trans_le (deleteAt_pos hf hq hm t)
  have he : i = bandIdx hf 0 := Fin.ext (by simpa only [band_val,Fin.val_zero,
    Nat.add_zero] using hi)
  have he' : j = bandIdx hf t := Fin.ext hj
  change 0 < (unit (P.alternation P.q) i).re ∧ (unit (P.alternation P.q) j).re < 0
  simp only [unit,PiLp.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,he,he',
    hp.alternation_val,Fin.val_zero,t,pow_zero,pow_one,one_mul,neg_one_mul,Complex.neg_re]
  exact ⟨mul_pos hpos h0,mul_neg_of_pos_of_neg hpos (neg_neg_of_pos h1)⟩

theorem J_nonzero (hd : 0 < δ) (hm : positiveMinors P.connector δ) (hr : P.rotating ω)
    (i : ℕ) (j : P.G.part i) : P.amplitude i (act P.J₀ P.w) j ≠ 0 := by
  have h := hp.first_pair hr.1
  obtain ⟨h₁,h₂⟩ := hp.sign_pair hd hm hr (firstE h) (secondE h) rfl rfl
  rw [amplitude,act_restrict]
  change act P.connector (act P.J₀ P.w) j.val ≠ 0
  rw [J_row h]
  apply ne_of_apply_ne Complex.re
  rw [Complex.sub_re,Complex.mul_re,Complex.mul_re,hm.1,hm.1,zero_mul,zero_mul,
    sub_zero,sub_zero,Complex.zero_re]
  exact (sub_pos.mpr ((mul_neg_of_pos_of_neg (hd.trans_le (hm.entry _ _)) h₂).trans
    (mul_pos (hd.trans_le (hm.entry _ _)) h₁))).ne'

theorem fixed (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) : P.fixedInput ω := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp.minor_prepared hd hm (le_refl P.starIndex)
  rw [minorInput_star] at h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁,h₂,h₃,h₅,hp.sign_pair hd hm hr,fun _ hi => before_vanish h₄ hi,
    fun i _ => hp.J_nonzero hd hm hr i,?_⟩
  intro i hi
  unfold d
  split
  · subst i
    exact norm_pos_iff.mpr h₅
  obtain ⟨t⟩ := hp.groups.nonempty (hi.trans_lt hp.star_lt)
  refine mul_pos (half_pos hr.2.2.1) (norm_pos_iff.mpr ?_)
  exact fun he => hp.J_nonzero hd hm hr i t (by rw [he];rfl)

theorem prepare (hd : 0 < δ) (hm : positiveMinors P.connector δ) :
    P.prepared P.minorInput ∧ ∀ i ≤ P.starIndex, realVec (P.minorInput i) :=
  ⟨⟨P.minorInput_star,fun _ hi => (hp.minor_prepared hd hm hi.le).2⟩,
    fun _ hi => (hp.minor_prepared hd hm hi).1⟩

end bounded
end Passage
end Crossing
