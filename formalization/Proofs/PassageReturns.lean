module

public import Proofs.FixedDriftLimits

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

theorem passageReturns (n k : ℕ) (M g b σ δ c : ℝ)
    (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ) (hc : 0 < c) :
    (∀ P : Passage n k, P.bounded M g → P.σ = σ → positiveMinors P.connector δ →
      P.variableLimits b) ∧
    ∃ r > (0 : ℝ), ∀ x₀ ∈ Ioo 0 r, ∃ (C μ : ℝ), 0 < C ∧ 0 < μ ∧
      ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
        positiveMinors P.connector δ → P.superReturn l b x₀ c C μ := by
  refine ⟨?_,Passage.super_uniform n k M g hb hs hd hc⟩
  intro P hp hσ hm
  have h : varyingData (fun _ => P) P.G P.D P.γ M g σ δ :=
    .of_forall fun _ => ⟨rfl,rfl,rfl,hσ,hp,hm⟩
  obtain ⟨hat,hl⟩ := (fixedDriftLimits _ _ _ _ _ _ _ _ _ hd hb h).2
  refine ⟨Set.Subset.antisymm ?_ ?_,hat⟩
  · rintro z ⟨l,x,v,hl',hx,hv⟩
    apply hl v l x z 1 one_pos hl' hx
    filter_upwards [hv] with i hi
    obtain ⟨_,⟨hi,hs⟩,he⟩ := hi
    exact ⟨hi,(hs.norm_restrict.trans hi).ge,he⟩
  intro z hz
  obtain ⟨v,x,hx,hv⟩ := hat _ hz
  have ht : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨_,_,fun i => v i,ht,hx.comp ht,?_⟩
  filter_upwards [ht.eventually hv,ht.eventually (eventually_gt_atTop 0)] with i hi hpos
  exact ⟨hpos,⟨hi.1,hi.2.2.1⟩,hi.2.2.2⟩

end Crossing
