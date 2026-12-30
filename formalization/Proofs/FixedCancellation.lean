module

public import Proofs.WindowScale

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

theorem fixedCancellation {n k : ℕ} (P : Passage n k) (M g b δ ω : ℝ)
    (hb : 1 < b) (hP : P.bounded M g) (hd : 0 < δ)
    (hm : positiveMinors P.connector δ) (hr : P.rotating ω) :
    P.fixedInput ω ∧
    (∀ x₀ > (0 : ℝ), ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ P.suppression ω b x₀ C c) ∧
    P.limitSet b (fun v => v = P.w) = P.exitInterval ∧
    (∀ x ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex), P.window ω b x) ∧
    P.mixture ω b := by
  have hf := hP.fixed hd hm hr
  refine ⟨hf,fun _ hx => hP.suppress hb hr hf hx,hP.fixed_exits hb hd hm hr hf,
    ?_,hP.mix hb hd hm hr hf⟩
  intro x hx η hη
  obtain ⟨d,h₀,hd'⟩ := exists_between (lt_min one_pos hη)
  obtain ⟨h₁,hη'⟩ := lt_min_iff.mp hd'
  have hleft : 1 < |-(1+d)| := by rw [abs_neg,abs_of_pos (by linarith : 0 < 1+d)];linarith
  have hright : 1 < |1+d| := by rwa [abs_neg] at hleft
  have hxb : x ∈ Ioo 0 b := ⟨(hP.endpoint_pos hP.groups.card_pos).trans hx.1,
    hx.2.trans (hP.endpoint_inside hb).2⟩
  obtain ⟨r,hopen⟩ := eventually_atTop.mp (hP.delay_test hb hd hm hf hxb)
  have hl := (hP.window_scale hb hr hf hx (tendsto_id : Tendsto (@id ℕ) atTop atTop)
    (tendsto_const_nhds (x := -(1+d)))).1
  filter_upwards [hP.window_out hb hd hm hr hf hx hleft,hP.window_out hb hd hm hr hf hx hright,
    hP.window_in hb hd hm hr hf hx (by linarith : 1-d < 1),
    hl.eventually (eventually_ge_atTop r)] with j hj hk hi hlow
  apply relative_component ⟨h₀,h₁⟩ hη'.le (hf.width_pos x j) hi hj hk
  exact fun u hu => (hopen u (le_trans hlow hu.1.le)).2

end Crossing
