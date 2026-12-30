module

public import Proofs.Mixture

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

theorem interior_exits (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) (hf : P.fixedInput ω)
    (hz : z ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex)) (R : ℝ) :
    ∃ l x : ℝ, R ≤ l ∧ 0 < l ∧ P.hitAt l b P.w x ∧ |x-z| ≤ 1/l := by
  have hd₀ := hf.2.2.2.2.2.2.2 0 (Nat.zero_le _)
  have h := hp.resonance hr hz.1 (tendsto_id : Tendsto (@id ℕ) atTop atTop)
    (tendsto_const_nhds (x := (P.d ω 0)⁻¹))
  have hlim := hp.interior_sum hr hf hz h
  rw [← mul_pow,inv_mul_cancel₀ hd₀.ne',one_pow] at hlim
  have hzb : z ∈ Ioo 0 b := ⟨(hp.endpoint_pos hp.groups.card_pos).trans hz.1,
    hz.2.trans (hp.endpoint_inside hb).2⟩
  have he := hp.time_accuracy hb hd hm hzb h.large (tendsto_const_nhds (x := (0:ℝ)))
    (V := fun _ => P.w) (.of_forall fun _ => ⟨hf.2.1,hf.2.2.1⟩)
    (by simpa only [zero_div,add_zero] using hlim) one_pos
  obtain ⟨j,⟨x,hx,he⟩,hR,hl⟩ := (he.and (h.large.eventually
    ((eventually_ge_atTop R).and (eventually_gt_atTop 0)))).exists
  refine ⟨_,x,hR,hl,hx,?_⟩
  rw [sub_zero,← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hl] at he
  rwa [le_div_iff₀ hl,mul_comm]

theorem fixed_exits (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hr : P.rotating ω) (hf : P.fixedInput ω) :
    P.limitSet b (fun v => v = P.w) = P.exitInterval := by
  apply Set.Subset.antisymm
  · have h := ((passageReturns n k M g b P.σ δ 1 hb hp.2.2.2 hd one_pos).1 P hp rfl hm).1
    rw [← h]
    rintro z ⟨l,x,v,hl,hx,hv⟩
    refine ⟨l,x,v,hl,hx,?_⟩
    filter_upwards [hv] with i hi
    exact ⟨hi.1,hi.2.1.symm ▸ (show ‖P.w‖ = 1 ∧ supported P.E P.w from
      ⟨hf.2.1,hf.2.2.1⟩),hi.2.2⟩
  intro z hz
  rw [exitInterval,← closure_Ioo (hp.strict_endpoints hr).ne,Metric.mem_closure_iff] at hz
  have he (i : ℕ) : ∃ l x : ℝ, i ≤ l ∧ 0 < l ∧ P.hitAt l b P.w x ∧
      |x-z| ≤ 1/l+1/((i:ℝ)+1) := by
    obtain ⟨y,hy,hdist⟩ := hz (1/((i:ℝ)+1)) (by positivity)
    obtain ⟨l,x,hR,hl,hx,he⟩ := hp.interior_exits hb hd hm hr hf hy i
    rw [dist_comm,Real.dist_eq] at hdist
    exact ⟨l,x,hR,hl,hx,(abs_sub_le _ y _).trans (add_le_add he hdist.le)⟩
  choose l x h using he
  have hl := tendsto_atTop_mono (fun i => (h i).1) tendsto_natCast_atTop_atTop
  refine ⟨l,x,fun _ => P.w,hl,tendsto_of_abs_bound
    (Eventually.of_forall fun i => (h i).2.2.2) ?_,Eventually.of_forall fun i =>
      ⟨(h i).2.1,rfl,(h i).2.2.1⟩⟩
  simpa only [Function.comp_def,zero_add] using (vanishing_inverse.comp hl).add
    (vanishing_inverse.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))))

end bounded
end Passage
end Crossing
