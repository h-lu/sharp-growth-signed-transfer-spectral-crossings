module

public import Proofs.Envelope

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
variable {H : ℝ}

theorem ExitData.first (h : P.ExitData l b x₀ c M K H C μ) (hp : P.bounded M g)
    (hx₀ : 0 < x₀) : P.firstEnvelope l b c (max H ((1+H)/(g*x₀/2))) := by
  intro v hv hE
  obtain ⟨hL,hf,hx⟩ := h.law.2.2 v hv hE
  have hh := h.levels v hv hE
  obtain ⟨xe,hxe⟩ := hh.hit
  obtain ⟨hxi,he⟩ := hh.inside xe hxe
  obtain ⟨y,hy,hu⟩ := hx xe ⟨hx₀.le.trans hxi.1,hxi.2⟩
  obtain ⟨z,hz⟩ := min_envelope hf
  have hl := zero_lt_one.trans_le h.one
  have hn := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv]; norm_num)
  have hd := (h.approx _ hxi).level hp.groups.dim_pos hn h.err hl
  rw [he,sub_zero] at hd
  have hε : 0 ≤ 1/l := by positivity
  have ht := hd.trans ((mul_le_of_le_one_right hε h.err).trans h.rate)
  change |P.modelLevel l v xe-y| ≤ H*P.τ (1/l) at hu
  have hbound : |y| ≤ (1+H)*P.τ (1/l) := by
    rw [abs_le] at ht hu ⊢
    constructor <;> linarith
  refine ⟨xe,z,hxe,hz,?_,hf.mono (div_le_div_of_nonneg_right (le_max_left _ _) hl.le)⟩
  apply (hp.locate hxi.1 hx₀ hy hbound hL hz).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hε.trans h.rate)

/-- The constants are uniform even when the profile and the connector vary. -/
theorem uniform_envelope (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hs : 0 < σ)
    (hd : 0 < δ) (hc : 0 < c) :
    ∃ H > (0:ℝ), ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      positiveMinors P.connector δ → P.firstEnvelope l b c H ∧ P.realizes l H ∧
        P.connector.det ≠ 0 := by
  by_cases hg : 0 < g
  · obtain ⟨r,hr,h⟩ := exit_data n k hb hs hd hc hg M
    obtain ⟨x₀,hx⟩ := exists_between hr.1
    obtain ⟨K,H,C,μ,_,hH,_,_,hh⟩ := h x₀ hx
    exact ⟨max H ((1+H)/(g*x₀/2)),hH.trans_le (le_max_left _ _),
      hh.mono fun l hl P hp hσ hm =>
        let w := hl P hp hσ hm
        ⟨w.first hp hx.1, w.law.1.mono (zero_lt_one.trans_le w.one) (le_max_left _ _),w.det⟩⟩
  exact ⟨1,one_pos,Eventually.of_forall fun _ _ hp => False.elim (hg hp.gap_pos)⟩

end Passage
end Crossing
