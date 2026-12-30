module

public import Proofs.Scattering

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

namespace Whole
variable [NeZero n]

theorem difference (ha : controlled A K) (hy : controlled Y K) (h : a ≤ b) :
    ‖U A 1 b a - U Y 1 b a‖ ≤ cap n K ^ 2 * (∫ t, ‖A t - Y t‖) := by
  let f := fun t => U Y 1 b t * (A t - Y t) * U A 1 t a
  have hc : Continuous f :=
    ((cont_rev hy.2.1 1 b).mul (ha.2.1.sub hy.2.1)).mul (cont ha.2.1 1 a)
  have hd (t : ℝ) : HasDerivAt (fun s => U Y 1 b s * U A 1 s a) (f t) t := by
    convert (reverse_one hy.2.1 t b).mul (forward_one ha.2.1 t a) using 1
    dsimp only [f]
    rw [mul_sub,sub_mul,neg_mul,mul_assoc,sub_eq_add_neg,add_comm]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable a b)
  rw [U_aa,U_aa,one_mul,mul_one] at he
  rw [← he]
  have hi : Integrable (fun t => A t - Y t) := ha.int.sub hy.int
  refine (intervalIntegral.norm_integral_le_of_norm_le h
    (g := fun t => cap n K ^ 2 * ‖A t - Y t‖) (Eventually.of_forall ?_)
    (hi.norm.const_mul _).intervalIntegrable).trans ?_
  · intro t _
    rw [sq,mul_right_comm]
    exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (hy.upper _ _) (norm_nonneg _))) (ha.upper _ _)
      (norm_nonneg _) (mul_nonneg (cap_pos _ _).le (norm_nonneg _)))
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mass_le hi h le_rfl) (sq_nonneg _)

theorem total_dist (ha : controlled A K) (hy : controlled Y K) :
    ‖total A - total Y‖ ≤ cap n K ^ 2 * (∫ t, ‖A t - Y t‖) := by
  apply le_of_tendsto (ha.tendsto.sub hy.tendsto).norm
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (0:ℝ)),
    tendsto_snd.eventually (eventually_le_atBot (0:ℝ))] with w hw hw'
  exact difference ha hy (hw'.trans hw)

theorem total_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → Path n}
    (ha : controlled A K) (hc : ∀ᶠ z in l, controlled (F z) K)
    (hl : ∀ t, Tendsto (fun z => F z t) l (𝓝 (A t))) :
    Tendsto (fun z => total (F z)) l (𝓝 (total A)) := by
  have hint : Tendsto (fun z => ∫ t, ‖F z t - A t‖) l (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => (K+K)*Tail.gauss t)
      (hc.mono fun z hz => (hz.int.sub ha.int).norm.aestronglyMeasurable) ?_
      (Tail.gauss_int.const_mul _) (Eventually.of_forall fun t => ?_)
    · apply hc.mono
      intro z hz
      apply Eventually.of_forall
      intro t
      rw [norm_norm]
      refine (norm_sub_le ..).trans ((add_le_add (hz.2.2 t) (ha.2.2 t)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left (Tail.shape_le t) (add_nonneg ha.1.le ha.1.le)
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hl t)
  rw [integral_zero] at hint
  have ht := hint.const_mul (cap n K ^ 2)
  rw [mul_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) (hc.mono fun _ h => total_dist h ha))

end Whole
end Crossing
