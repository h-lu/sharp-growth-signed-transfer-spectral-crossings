module

public import Proofs.VaryingLosses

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

namespace varyingData
variable {F : ℝ → Passage n k} {D₀ : RMat n} {γ : ℕ → ℝ}
  (h : varyingData F G D₀ γ M g σ δ)
include h

theorem estimates (hd : 0 < δ) (hb : 1 < b) (hc : 0 < c) :
    ∃ H > (0:ℝ), ∀ᶠ l in atTop, (F l).firstEnvelope l b c H ∧ (F l).realizes l H ∧
      (F l).connector.det ≠ 0 := by
  obtain ⟨l,_,_,_,hσ,hp,_⟩ := h.exists
  have hs : 0 < σ := hσ ▸ hp.2.2.2
  obtain ⟨H,hH,hh⟩ := Passage.uniform_envelope n k M g hb hs hd hc
  refine ⟨H,hH,?_⟩
  filter_upwards [h,hh] with l hl he
  exact he _ hl.2.2.2.2.1 hl.2.2.2.1 hl.2.2.2.2.2

theorem attain (hd : 0 < δ) (hb : 1 < b)
    (hx : x ∈ Icc (√(γ G.last/γ 0)) (√(γ G.last/γ (G.reach (G.size G.last))))) :
    ∃ (v : ℝ → Vec n) (y : ℝ → ℝ), Tendsto y atTop (𝓝 x) ∧
    ∀ᶠ l in atTop, ‖v l‖ = 1 ∧ realVec (v l) ∧ supported (G.part G.last) (v l) ∧
      (F l).hitAt l b (v l) (y l) := by
  obtain ⟨H,hH,hh⟩ := h.estimates hd hb one_pos
  have hs : ∀ᶠ l in atTop, ∃ u : Vec n × ℝ, ‖u.1‖ = 1 ∧ realVec u.1 ∧
      supported (G.part G.last) u.1 ∧ (F l).hitAt l b u.1 u.2 ∧
      |u.2-x| ≤ H*(log l/l)+(H/l)/(g*x/2) := by
    filter_upwards [h,hh,eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with l hl he hl' hlog
    obtain ⟨hg,_,hγ,_,hp,_⟩ := hl
    have hx' : x ∈ (F l).exitInterval := by
      simpa only [Passage.exitInterval,Passage.endpoint,Passage.starIndex,hg,hγ] using hx
    obtain ⟨v,y,hv,hr,hE,hy,he'⟩ := hp.attain_exit hx' he.2.2 he.1 he.2.1 hl' hlog hH
    exact ⟨(v,y),hv,hr,by simpa only [Passage.E,hg] using hE,hy,he'⟩
  obtain ⟨u,hu⟩ := event_selection hs
  refine ⟨fun l => (u l).1,fun l => (u l).2,?_,hu.mono fun _ ht =>
    ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩⟩
  have ht : Tendsto (fun l : ℝ => H/l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_abs_bound (hu.mono fun _ hh => hh.2.2.2.2)
  simpa only [mul_zero,zero_div,add_zero] using
    (Passage.log_decay.const_mul H).add (ht.div_const (g*x/2))

theorem accumulate (hd : 0 < δ) (hb : 1 < b) (hc : 0 < c)
    {l x : ℕ → ℝ} {v : ℕ → Vec n} {z : ℝ}
    (hl : Tendsto l atTop atTop) (hx : Tendsto x atTop (𝓝 z))
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1 ∧ c ≤ ‖restrictVec (v i) (G.part G.last)‖ ∧
      (F (l i)).hitAt (l i) b (v i) (x i)) :
    z ∈ Icc (√(γ G.last/γ 0)) (√(γ G.last/γ (G.reach (G.size G.last)))) := by
  let r := G.reach (G.size G.last)
  obtain ⟨H,hH,hh⟩ := h.estimates hd hb hc
  have he : ∀ᶠ i in atTop, √(γ G.last/γ 0) - H*(log (l i)/l i) ≤ x i ∧
      x i ≤ √((γ G.last+2*(H/l i))/γ r)+H*(log (l i)/l i) := by
    filter_upwards [hl.eventually h,hl.eventually hh,hv,hl.eventually (eventually_gt_atTop 0),
      (tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with i hp hf hv hi ht
    obtain ⟨hg,_,hγ,_,hp,_⟩ := hp
    have hE : c ≤ ‖restrictVec (v i) (F (l i)).E‖ := by rw [Passage.E,hg];exact hv.2.1
    have h' := hp.hit_bounds hf.2.2 hf.1 hi ht hH hv.1 hE hv.2.2
    simpa only [Passage.endpoint,Passage.starIndex,hg,hγ] using h'
  have ht : Tendsto (fun i => H/l i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have hh' : Tendsto (fun i => H*(log (l i)/l i)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (Passage.log_decay.comp hl).const_mul H
  constructor
  · simpa only [sub_zero] using le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub hh') hx (he.mono fun _ h => h.1)
  simpa only [mul_zero,add_zero] using le_of_tendsto_of_tendsto hx
    ((((ht.const_mul 2).const_add (γ G.last)).div_const (γ r)).sqrt.add hh')
    (he.mono fun _ h => h.2)

end varyingData
end Crossing
