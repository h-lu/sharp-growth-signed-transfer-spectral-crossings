module

public import Proofs.PreparedTerms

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
variable {ι : Type*} {f : Filter ι} {L T : ι → ℝ} {z : ℝ} {V : ι → Vec n}

theorem vanishing_channel (hL : Tendsto L f atTop) (hT : Tendsto T f (𝓝 t))
    (hv : Tendsto V f (𝓝 v)) (hi : P.action i z < 0) :
    Tendsto (fun u => P.channel (L u) (z+T u/L u) i (V u)) f (𝓝 0) := by
  have ha := (P.amplitude_cont i).continuousAt.tendsto.comp hv
  have he := P.tendsto_lower i hL hL (zero_diff L f) hT hi
  simp only [mul_zero,sub_zero] at he
  simpa only [channel,Function.comp_def,zero_smul,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (he.smul ha).norm.pow 2

theorem channel_sum {r m : ℕ} {F : ℕ → ι → ℝ} {w : ℕ → ℝ} (hr : r < m)
    (hl : ∀ i ≤ r, Tendsto (F i) f (𝓝 (w i)))
    (hu : ∀ i < m, r < i → Tendsto (F i) f (𝓝 0)) :
    Tendsto (fun u => ∑ i ∈ Finset.range m, F i u) f
      (𝓝 (∑ i ∈ Finset.range (r+1), w i)) := by
  let I := (Finset.range m).filter fun i => i ≤ r
  have he : I = Finset.range (r+1) := by ext; simp [I];omega
  rw [← he]
  unfold I
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro i hi
  split_ifs with h
  · exact hl i h
  exact hu i (Finset.mem_range.mp hi) (lt_of_not_ge h)

namespace bounded
variable {ω : ℝ} {W : ℕ → Vec n} {a₀ : ℕ → ℝ} (hp : P.bounded M g)
include hp

theorem many_limit (hr : P.rotating ω) (hf : P.fixedInput ω) (ha : a₀ P.starIndex = 1)
    (hw : P.prepared W) (t : ℝ) :
    Tendsto (fun l => ‖act (P.model l (P.endpoint P.starIndex + t/l))
      (P.preparedInput ω a₀ W l)‖^2) atTop (𝓝 (P.timeSum (P.manyWeight a₀ W) t)) := by
  let z := P.endpoint P.starIndex
  let V := fun l => unit (P.combination a₀ W l)
  let F (i : ℕ) (l : ℝ) := P.channel l (z+t/l) i (V l)
  have ht : Tendsto (fun l => ∑ i ∈ Finset.range P.G.count, F i l) atTop
      (𝓝 (P.timeSum (P.manyWeight a₀ W) t)) := by
    unfold timeSum
    apply channel_sum hp.star_lt
    · intro i hi
      have hh := tendsto_channel (P.tendsto_factor i z (t := t)
        (L := fun l : ℝ => l) tendsto_id (zero_diff _ _) tendsto_const_nhds)
        (hp.prepared_part hf hw ha hi)
      rw [amplitude_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← exp_nat_mul] at hh
      push_cast at hh
      rw [show 2*(P.γ i*z*t) = 2*P.γ i*z*t by ring] at hh
      exact hh
    intro i hi hij
    exact vanishing_channel (L := fun l : ℝ => l) (T := fun _ => t) tendsto_id
      tendsto_const_nhds (hp.unit_combination hf hw ha) (hp.action_neg hi hij)
  apply ht.congr'
  filter_upwards [hp.prepared_entry hr hf ha hw] with l hl
  rw [hp.model_sq hr hl.2,hp.prepared_turn hr]

end bounded
end Passage
end Crossing
