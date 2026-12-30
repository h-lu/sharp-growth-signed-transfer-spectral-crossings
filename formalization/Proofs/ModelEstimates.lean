module

public import Proofs.ModelLaw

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

/-- Instantiate the two-sided connection law with reversed incoming columns. -/
def atPoint (P : Passage n k) (l x c C g τ : ℝ) :=
  connectionEstimates (P.outgoing l x) (P.inward l) P.reversed (1/l) τ C ∧
  (degrees n fun j =>
    finiteError (minorMax (P.outgoing l x) (P.inward l) P.reversed (1/l) j)
      ((P.outgoing l x).leading j + (P.inward l).leading j) (C*(1/l))) ∧
  incomingEstimate (P.outgoing l x) (P.inward l) P.reversed (1/l) τ (g/2) c C

namespace bounded
variable (h : P.bounded M g)
include h

theorem point_vector (hp : P.atPoint l x c C g τ)
    (hv : ‖v‖ = 1) (hE : c ≤ ‖restrictVec v P.E‖) (ht : 1/l ≤ τ) (hc : 0 < C) :
    decreasingLosses P.G.last (P.losses l v) ∧ finiteError (P.losses l v P.starIndex) 0 (C/l) ∧
      ∃ y, P.dominates l v x y ∧ |(1/l) * log ‖act (P.model l x) v‖ - y| ≤ 3*C*τ := by
  obtain ⟨⟨h₁,_⟩,_,h₂⟩ := hp
  specialize h₁ v hv
  specialize h₂ (h.entry_gap l) v hv ((h.groups.rev_entry v).symm ▸ hE)
  dsimp only at h₁ h₂
  have hk : (P.outgoing l x).G.reach ((P.inward l).G.size 0) = P.starIndex := by
    simp only [outgoing,inward,h.groups.flip_size,starIndex]
  rw [hk] at h₂
  have hL := h.losses_eq l v
  change lossList (P.outgoing l x).G P.reversed _ _ = _ at hL
  rw [hL,h.weighted_eq] at h₁
  rw [hL,mul_one_div] at h₂
  obtain ⟨hl,hm⟩ := h₁
  obtain ⟨hz,hf,s,t,hs,ht',herr⟩ := h₂
  obtain ⟨y,hy,he⟩ := h.loss_max hl hf x
  refine ⟨hl,hf,y,hy,?_⟩
  obtain ⟨u,hu,hu'⟩ := hm
  obtain rfl := EReal.coe_injective (hu.symm.trans hs)
  have heq := EReal.coe_injective (ht'.symm.trans he)
  rw [show (P.inward l).a 0 = -P.γ P.G.last/2 by simp [inward]] at hz
  have ht₀ := mul_le_mul_of_nonneg_left ht hc.le
  rw [mul_one_div] at ht₀
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hu').2,(abs_le.mp hz).1,(abs_le.mp herr).1],
    by linarith [(abs_le.mp hu').1,(abs_le.mp hz).2,(abs_le.mp herr).2]⟩

theorem point_volume (hp : P.atPoint l x c C g τ) (ht : 1/l ≤ τ) (hc : 0 < C)
    (hj : j ∈ Icc 1 n) :
    |(1/l) * log (vol j (P.model l x)) - P.weightSum j x| ≤ 2*C*τ := by
  have he := (hp.1.2 j hj).compare (hp.2.1 j hj)
  rw [h.weighted_eq,h.leading_eq] at he
  exact he.trans (by linarith [mul_le_mul_of_nonneg_left ht hc.le])

end bounded

theorem connection_cap (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hs : 0 < σ) :
    ∃ B ≥ (1:ℝ), ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      invBound P.connector B ∧ invBound P.reversed B := by
  obtain ⟨B,_,_,_,hh,_⟩ := passageApproximation n k M g b 1 σ hb one_pos hs
  refine ⟨max 1 B,le_max_left ..,?_⟩
  intro P hp hσ
  let _ := hp.ne
  obtain ⟨_,_,_,hd,hb⟩ := (hh P hp hσ).1
  have hz : invBound P.connector (max 1 B) :=
    ⟨hd,((le_add_of_nonneg_right (norm_nonneg _)).trans hb).trans (le_max_right ..),
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hb).trans (le_max_right ..)⟩
  exact ⟨hz,by simpa only [reversed,mul_one] using hz.mul (reverse_bound n)⟩

theorem realizes.mono (h : P.realizes l C) (hl : 0 < l) (hle : C ≤ K) :
    P.realizes l K := by
  intro L hL
  obtain ⟨v,hr,hv,hs,hw⟩ := h L hL
  refine ⟨v,hr,hv,hs,fun i hi => ?_⟩
  rcases hw i hi with h|⟨x,y,hx,hy,he⟩
  · exact .inl h
  exact .inr ⟨x,y,hx,hy,he.trans (div_le_div_of_nonneg_right hle hl.le)⟩

end Passage
end Crossing
