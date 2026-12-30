module

public import Proofs.ResonanceTerms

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
variable {ι : Type*} {f : Filter ι} {J : ι → ℕ} {A₀ U L T : ι → ℝ} {ω z α : ℝ}

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem strict_endpoints (hr : P.rotating ω) :
    P.endpoint 0 < P.endpoint P.starIndex := by
  by_contra! h
  have he := hp.action_mono hp.groups.card_pos (hp.endpoint_pos hp.star_lt).le h
  exact (hp.action_pos hr.1).not_ge (he.trans_eq (hp.endpoint_action hp.groups.card_pos))

theorem resonance_sum (hr : P.rotating ω) (hf : P.fixedInput ω)
    (hz : z ∈ Ioc (P.endpoint 0) (P.endpoint P.starIndex))
    (h : P.Resonance ω z α f U L) (ht : Tendsto T f (𝓝 t)) :
    Tendsto (fun u => ‖act (P.model (L u) (z+T u/L u)) P.w‖^2) f
      (𝓝 (α^2*(P.d ω 0)^2*exp (2*P.γ 0*z*t) +
        if z = P.endpoint P.starIndex then
          (P.d ω P.starIndex)^2*exp (2*P.γ P.starIndex*z*t) else 0)) := by
  have hz' := (hp.endpoint_pos hp.groups.card_pos).trans hz.1
  let F (i : ℕ) (u : ι) := P.channel (L u) (z+T u/L u) i (P.spun ω (L u))
  let w (i : ℕ) := if i = P.starIndex then
      if z = P.endpoint P.starIndex then (P.d ω i)^2*exp (2*P.γ i*z*t) else 0
    else if i = 0 then α^2*(P.d ω 0)^2*exp (2*P.γ 0*z*t) else 0
  have hs (i : ℕ) (hi : i ≤ P.starIndex) : Tendsto (F i) f (𝓝 (w i)) := by
    rcases hi.eq_or_lt with he|h₁
    · subst i
      rw [show w P.starIndex = _ from ite_eq_left (rfl : P.starIndex = _)]
      split_ifs with he
      · exact h.last hp he ht
      have ha := (hp.action_increases hp.star_lt hz'.le (lt_of_le_of_ne hz.2 he)).trans_eq
        (hp.endpoint_action hp.star_lt)
      exact vanishing_channel h.large ht h.spin ha
    unfold w
    rw [ite_eq_right h₁.ne]
    split_ifs with he
    · subst i
      exact h.first hr hf ht
    exact h.middle hp hf hz' ht h₁ (Nat.pos_of_ne_zero he)
  have hu (i : ℕ) (hi : i < P.G.count) (hi' : P.starIndex < i) :
      Tendsto (F i) f (𝓝 0) := vanishing_channel h.large ht h.spin
        ((hp.action_mono hi hz'.le hz.2).trans_lt (hp.action_neg hi hi'))
  have hh := channel_sum hp.star_lt hs hu
  rw [Finset.sum_range_succ,Finset.sum_eq_single 0] at hh
  · have hw : w 0 = α^2*(P.d ω 0)^2*exp (2*P.γ 0*z*t) := by simp [w,hr.1.ne]
    rw [hw] at hh
    simp only [w,ite_true] at hh
    apply hh.congr
    intro u
    rw [hp.model_sq hr hf.2.2.1]
    rfl
  · intro i hi he
    simp [w,he,(Finset.mem_range.mp hi).ne]
  exact fun h => (h (Finset.mem_range.mpr hr.1)).elim

theorem interior_sum (hr : P.rotating ω) (hf : P.fixedInput ω)
    (hz : z ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex))
    (h : P.Resonance ω z α f U L) :
    Tendsto (fun u => ‖act (P.model (L u) z) P.w‖^2) f (𝓝 (α^2*(P.d ω 0)^2)) := by
  simpa only [zero_div,add_zero,mul_zero,exp_zero,mul_one,ite_eq_right hz.2.ne] using
    hp.resonance_sum hr hf ⟨hz.1,hz.2.le⟩ h (tendsto_const_nhds (x := (0:ℝ)))

end bounded
end Passage
end Crossing
