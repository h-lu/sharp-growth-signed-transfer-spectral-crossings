module

public import Proofs.AttainExit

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

theorem event_selection {α β : Type*} [Nonempty β] {f : Filter α} {Q : α → β → Prop}
    (h : ∀ᶠ a in f, ∃ b, Q a b) : ∃ u : α → β, ∀ᶠ a in f, Q a (u a) := by
  classical
  have hh (a : α) : ∃ b, (∃ w, Q a w) → Q a b := by
    by_cases hw : ∃ w, Q a w
    · exact ⟨hw.choose,fun _ => hw.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun hw' => (hw hw').elim⟩
  choose u hu using hh
  exact ⟨u,h.mono hu⟩

theorem tendsto_of_abs_bound {α : Type*} {f : Filter α} {x y : α → ℝ} {z : ℝ}
    (h : ∀ᶠ a in f, |x a-z| ≤ y a) (hy : Tendsto y f (𝓝 0)) : Tendsto x f (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy
    (.of_forall fun _ => dist_nonneg) (by simpa only [Real.dist_eq] using h)

theorem realized_convergence {d : ℕ} {L : ℕ → EReal} {T : ℝ → ℕ → EReal}
    (h : ∀ᶠ l in atTop, realizesLosses d L (T l) (C/l)) (hi : i ≤ d) :
    Tendsto (fun l => T l i) atTop (𝓝 (L i)) := by
  by_cases ht : L i = ⊤
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with l hl
    rcases hl _ hi with ⟨_,he⟩|⟨u,w,hu,_⟩
    · exact ht.trans he.symm
    exact (EReal.coe_ne_top _ (hu.symm.trans ht)).elim
  have hf : ∀ᶠ l in atTop, ∃ u w : ℝ, L i = (u : EReal) ∧ T l i = (w : EReal) ∧
      |w-u| ≤ C/l := h.mono fun _ hl => (hl i hi).resolve_left (fun hh => ht hh.1)
  obtain ⟨_,u,_,hu,_⟩ := hf.exists
  rw [hu]
  have hT : Tendsto (fun l => (T l i).toReal) atTop (𝓝 u) := by
    apply tendsto_of_abs_bound _ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun l : ℝ => C/l) atTop (𝓝 0))
    filter_upwards [hf] with l hl
    obtain ⟨u',w,hu',hw,he⟩ := hl
    rw [hw,EReal.toReal_coe,EReal.coe_injective (hu.symm.trans hu')]
    exact he
  apply (EReal.tendsto_coe.mpr hT).congr'
  filter_upwards [hf] with l hl
  obtain ⟨_,w,_,hw,_⟩ := hl
  simp [hw]

namespace varyingData
variable {F : ℝ → Passage n k} {D₀ : RMat n} {γ : ℕ → ℝ}

theorem losses (h : varyingData F G D₀ γ M g σ δ)
    (hr : ∀ᶠ l in atTop, (F l).realizes l C) : varyingLosses F G C := by
  intro L hL
  let d := G.reach (G.size G.last)
  have he : ∀ᶠ l in atTop, ∃ v : Vec n, realVec v ∧ ‖v‖ = 1 ∧
      supported (G.part G.last) v ∧ realizesLosses d L ((F l).losses l v) (C/l) := by
    filter_upwards [h,hr] with l hl he
    unfold Passage.realizes Passage.E Passage.starIndex at he
    rw [hl.1] at he
    exact he L hL
  obtain ⟨v,hv⟩ := event_selection he
  exact ⟨v,hv,fun _ hi => realized_convergence (hv.mono fun _ hh => hh.2.2.2) hi⟩

end varyingData
end Crossing
