module

public import Proofs.SideFactors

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

theorem finiteError.compare {z : EReal} (h : finiteError z x a) (h' : finiteError z y b) :
    |x-y| ≤ a+b := by
  obtain ⟨u,hu,hx⟩ := h
  obtain ⟨w,hw,hy⟩ := h'
  obtain rfl := EReal.coe_injective (hu.symm.trans hw)
  exact (abs_sub_le _ u _).trans (add_le_add (by rwa [abs_sub_comm]) hy)

namespace Passage

/-- The maximum over all finite losses through the first full-rank cut. -/
def dominates (P : Passage n k) (l : ℝ) (v : Vec n) (x y : ℝ) : Prop :=
  (∃ i ≤ P.starIndex, ∃ u : ℝ, P.losses l v i = (u : EReal) ∧ y = P.action i x - u) ∧
  ∀ j ≤ P.starIndex, ∀ r : ℝ, P.losses l v j = (r : EReal) → P.action j x - r ≤ y

def modelLaw (P : Passage n k) (l b c C : ℝ) : Prop :=
  P.realizes l C ∧
  (∀ x ∈ Icc 0 b, degrees n fun j =>
    |(1/l) * log (vol j (P.model l x)) - P.weightSum j x| ≤ C * P.τ (1/l)) ∧
  ∀ v : Vec n, ‖v‖ = 1 → c ≤ ‖restrictVec v P.E‖ →
    decreasingLosses P.G.last (P.losses l v) ∧ finiteError (P.losses l v P.starIndex) 0 (C/l) ∧
    ∀ x ∈ Icc 0 b, ∃ y, P.dominates l v x y ∧
      |(1/l) * log ‖act (P.model l x) v‖ - y| ≤ C * P.τ (1/l)

theorem bounded.star_le (h : P.bounded M g) : P.starIndex ≤ P.G.last :=
  h.groups.reach_le (P.G.size_le _)

theorem bounded.star_lt (h : P.bounded M g) : P.starIndex < P.G.count :=
  h.star_le.trans_lt h.groups.last_lt

theorem bounded.loss_max (h : P.bounded M g) (hL : decreasingLosses P.G.last (P.losses l v))
    (hw : finiteError (P.losses l v P.starIndex) 0 a) (x : ℝ) :
    ∃ y, P.dominates l v x y ∧
      prefixMax (P.outgoing l x) (P.losses l v) P.starIndex = ((y+P.γ P.G.last/2 : ℝ) : EReal) := by
  obtain ⟨w,hw,_⟩ := hw
  obtain ⟨i,hi,u,hu,_,he,hm⟩ := prefix_maximum (P.outgoing l x) hL h.star_le
    ⟨P.starIndex,le_rfl,by rw [hw];exact EReal.coe_ne_top _⟩
  refine ⟨P.action i x-u,⟨⟨i,hi,u,hu,rfl⟩,?_⟩,?_⟩
  · intro j hj r hr
    have hh := hm j hj r hr
    simp only [outgoing] at hh
    unfold action
    linarith
  rw [he]
  congr 1
  simp only [outgoing,action]
  ring

theorem bounded.matched (h : P.bounded M g) (hb : 0 < B) (he : 0 < l)
    (hreal : realMat P.connector) (hz : invBound P.reversed B)
    (ho : (P.outgoing l x).valid (1/l) τ B) (hi : (P.inward l).valid (1/l) τ B)
    (ha : onIncoming (P.outgoing l x) (P.inward l) P.reversed δ) (hd : 0 < δ)
    (hC : LossPlan.budget n δ B ≤ C) : P.realizes l C := by
  intro L hL
  have hk : (P.outgoing l x).G.reach ((P.inward l).G.size 0) = P.starIndex := by
    simp only [outgoing,inward,h.groups.flip_size,starIndex]
  rw [← hk] at hL
  obtain ⟨v,hv,hs,hl,hr⟩ := LossPlan.choose ho hi (by positivity) hd hb hz ha hL hC
  have hm := hr (hreal.mul (reverse_real n))
    (((reverse_real n).mul (P.rotation_real _)).mul (reverse_real n)) (reverse_real n)
  refine ⟨v,hm,hv,(h.groups.rev_support v).mp hs,?_⟩
  change realizesLosses _ L (lossList P.G P.reversed (1/l) ((P.inward l).incident (1/l) v)) _ at hl
  rw [h.losses_eq,mul_one_div] at hl
  rw [← hk]
  exact hl

end Passage
end Crossing
