module

public import Proofs.RotationError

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

theorem manyGroups {n k : ℕ} (P : Passage n k) (M g b δ ω : ℝ)
    (hb : 1 < b) (hP : P.bounded M g) (hd : 0 < δ)
    (hm : positiveMinors P.connector δ) (hr : P.rotating ω) :
    (∀ x₀ > (0 : ℝ), ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ᶠ l in atTop,
      ∀ x ∈ Icc x₀ b, ∀ v : Vec n, ‖v‖ = 1 → supported P.E v →
        |‖act (P.exact l x) v‖^2 - P.rotationSum ω l x v| ≤ C*Real.exp (-c*l^2)) ∧
    P.many ω b := by
  have hf := hP.fixed hd hm hr
  refine ⟨fun _ hx => hP.rotation_error hb hr hx,⟨P.minorInput,hP.prepare hd hm⟩,?_⟩
  intro a W ha hw
  have hn := (hP.combination_limit ha hw).norm
  rw [hf.2.1] at hn
  have hu : ∃! t, P.manyEquation a W t := hP.time_root (Passage.many_weight_pos hf ha hw)
  refine ⟨hn,hu,?_⟩
  intro η hη
  obtain ⟨t,ht,_⟩ := hu
  have hlim := hP.many_limit hr hf ha hw t
  change P.timeSum (P.manyWeight a W) t = 1 at ht
  rw [ht] at hlim
  have hh := hP.time_accuracy hb hd hm (hP.endpoint_inside hb) (L := fun l => l)
    (T := fun _ => t) tendsto_id tendsto_const_nhds (hP.prepared_entry hr hf ha hw) hlim hη
  filter_upwards [hh] with l hl
  obtain ⟨xe,hxe,he⟩ := hl
  exact ⟨xe,t,hxe,ht,he⟩

end Crossing
