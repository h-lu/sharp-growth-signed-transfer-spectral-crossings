module

public import Proofs.SuperReturn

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
variable {z : ℝ}

/-- Earliest level of a finite loss, with the vanishing channels omitted. -/
theorem min_envelope (h : finiteError (P.losses l v P.starIndex) 0 a) :
    ∃ z, P.envelope l v z := by
  classical
  let I := (Finset.range (P.starIndex+1)).filter
    (fun i => ∃ u : ℝ, P.losses l v i = (u : EReal))
  let f := fun i => √((P.γ P.G.last + 2*(P.losses l v i).toReal)/P.γ i)
  have hi : I.Nonempty := by
    obtain ⟨u,hu,_⟩ := h
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),u,hu⟩⟩
  obtain ⟨i,hm,hl⟩ := Finset.exists_min_image I f hi
  obtain ⟨hi,u,hu⟩ := Finset.mem_filter.mp hm
  refine ⟨f i,⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),u,hu,by simp [f,hu]⟩,?_⟩
  rintro _ ⟨j,hj,w,hw,rfl⟩
  have ht := hl j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),w,hw⟩)
  simpa only [f,hw,EReal.toReal_coe] using ht

theorem bounded.envelope_root (hp : P.bounded M g) (hz : P.envelope l v z)
    (hL : decreasingLosses P.G.last (P.losses l v)) :
    0 ≤ z ∧ P.dominates l v z 0 := by
  have h (i) (hi : i ≤ P.starIndex) (u : ℝ) (hu : P.losses l v i = (u : EReal)) :
      P.action i (√((P.γ P.G.last+2*u)/P.γ i)) = u := by
    have h₀ := (hL.2 i (hi.trans hp.star_le)).1
    rw [hu,← EReal.coe_zero,EReal.coe_le_coe_iff] at h₀
    have h₁ := hp.pos hp.groups.last_lt
    have h₂ := hp.pos (hi.trans_lt hp.star_lt)
    rw [action,sq_sqrt (by positivity),mul_div_cancel₀ _ h₂.ne']
    ring
  obtain ⟨i,hi,u,hu,hz'⟩ := hz.1
  have hn : 0 ≤ z := hz'.symm ▸ sqrt_nonneg _
  refine ⟨hn,⟨i,hi,u,hu,by rw [hz',h i hi u hu,sub_self]⟩,?_⟩
  intro j hj w hw
  have hh := hz.2 (show √((P.γ P.G.last+2*w)/P.γ j) ∈ _ from
    ⟨j,hj,w,hw,rfl⟩)
  apply sub_nonpos.mpr
  refine le_trans ?_ (h _ hj _ hw).le
  unfold action
  have := hp.pos (hj.trans_lt hp.star_lt)
  gcongr

theorem bounded.max_slope (hp : P.bounded M g) (h₁ : P.dominates l v x a)
    (h₂ : P.dominates l v y b) (hxy : x ≤ y) (hx₀ : 0 ≤ x₀) (ht : x₀ ≤ x+y) :
    (g*x₀/2)*(y-x) ≤ b-a := by
  obtain ⟨i,hi,u,hu,rfl⟩ := h₁.1
  have hh := hp.gamma_bounds (hi.trans_lt hp.star_lt)
  have h₃ : g*x₀ ≤ P.γ i*(x+y) :=
    mul_le_mul hh.1 ht hx₀ (hp.pos (hi.trans_lt hp.star_lt)).le
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hxy)
  have hb := h₂.2 i hi u hu
  unfold action at *
  linarith

theorem bounded.locate (hp : P.bounded M g) (hx : x₀ ≤ x) (hx₀ : 0 < x₀)
    (h : P.dominates l v x y) (h' : |y| ≤ r) (hL : decreasingLosses P.G.last (P.losses l v))
    (hz : P.envelope l v z) : |x-z| ≤ r/(g*x₀/2) := by
  obtain ⟨hn,hr⟩ := hp.envelope_root hz hL
  rw [le_div_iff₀ (half_pos (mul_pos hp.gap_pos hx₀)),mul_comm]
  rcases le_total z x with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (hp.max_slope hr h hle hx₀.le (by linarith)).trans (by linarith [(abs_le.mp h').2])
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (hp.max_slope h hr hle hx₀.le (by linarith)).trans (by linarith [(abs_le.mp h').1])

end Passage
end Crossing
