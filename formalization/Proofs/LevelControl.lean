module

public import Proofs.ModelMonotone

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

/-- Both crossings, with a slope bound only on the outgoing interval. -/
structure levelControl (P : Passage n k) (l b x₀ κ : ℝ) (v : Vec n) : Prop where
  hit : ∃ x, P.hitAt l b v x
  model : ∃! z, z ∈ Icc x₀ b ∧ ‖act (P.model l z) v‖ = 1
  inside : ∀ x, P.hitAt l b v x → x ∈ Icc x₀ b ∧ P.trueLevel l v x = 0
  slope : ∀ x ∈ Icc x₀ b, ∀ y ∈ Icc x₀ b, x ≤ y →
    κ*(y-x) ≤ P.trueLevel l v y - P.trueLevel l v x

theorem levels (hp : P.bounded M g) (hZ : P.connector.det ≠ 0) (hl : 0 < l)
    (hx : 0 < x₀) (hout : outward (P.A (1/l)) (1/l) (-1) (-x₀) x₀ b K v)
    (h₀ : P.modelLevel l v x₀ ≤ 0) (hm : 0 ≤ P.modelLevel l v b)
    (ht : 0 ≤ P.trueLevel l v b) : P.levelControl l b x₀ K v := by
  obtain ⟨he,hxb,hK,hh,hR⟩ := hout
  have hab := he.1.le.trans he.2.1
  have hA := (P.cont_A (1/l)).integrableOn_Icc (a := -1) (b := b) (μ := volume)
  have hε : 0 < 1/l := by positivity
  have hneg (x) (h : x ∈ Ioc (-1) x₀) : P.trueLevel l v x < 0 := by
    rcases le_total x (-x₀) with h'|h'
    · exact he.level_neg hε hA x ⟨h.1,h'⟩
    exact hh x ⟨h',h.2⟩
  have ha := he.1.trans_le hxb.1
  have hx' := left_mem_Icc.mpr hab
  have hsl (x) (h₁ : x ∈ Icc x₀ b) (y) (h₂ : y ∈ Icc x₀ b) (h : x ≤ y) :=
    level_slope ha.le hxb.2 hA hx' he.nonzero hε hR h₁ h₂ h
  constructor
  · have hcont := (level_cont hab hA hx' he.nonzero (1/l)).mono (Icc_subset_Icc_left ha.le)
    have hmon : StrictMonoOn (P.trueLevel l v) (Icc x₀ b) :=
      fun x hx y hy h => sub_pos.mp
        ((mul_pos hK (sub_pos.mpr h)).trans_le (hsl x hx y hy h.le))
    obtain ⟨x,hx⟩ := (zero_outward ha hxb.2 hcont hneg hmon).1.mpr ht
    exact ⟨x,(firstReturn_iff hab hε hA he.nonzero).mpr hx⟩
  · obtain ⟨hc,hmon⟩ := hp.model_monotone hZ hl he.nonzero hx hxb.2
    obtain ⟨z,hz,heq⟩ := intermediate_value_Icc hxb.2 hc
      (show (0:ℝ) ∈ Icc (P.modelLevel l v x₀) (P.modelLevel l v b) from ⟨h₀,hm⟩)
    have hv (x) := model_level_zero (x := x) hZ hl he.nonzero
    exact ⟨z,⟨hz,(hv z).mp heq⟩,fun x h => hmon.injOn h.1 hz (((hv x).mpr h.2).trans heq.symm)⟩
  · intro x hx
    have hw := ((firstReturn_iff hab hε hA he.nonzero).mp hx).2.1
    exact ⟨⟨le_of_not_gt fun h => (hneg x ⟨hx.1.1,h.le⟩).ne hw,hx.1.2⟩,hw⟩
  exact hsl

theorem levelControl.compare (h : P.levelControl l b x₀ K v) (hK : 0 < K)
    (hz : x ∈ Icc x₀ b) (he : |P.trueLevel l v x| ≤ r) (hy : P.hitAt l b v y) :
    |y-x| ≤ r/K := slope_location h.slope hK hz he (h.inside y hy).1 (h.inside y hy).2

theorem levelControl.unique (h : P.levelControl l b x₀ K v) (hK : 0 < K)
    (hx : P.hitAt l b v x) (hy : P.hitAt l b v y) : x = y := by
  have he := h.compare hK (h.inside y hy).1 (r := 0) (by rw [(h.inside y hy).2,abs_zero]) hx
  simpa [sub_eq_zero] using he

end Passage
end Crossing
