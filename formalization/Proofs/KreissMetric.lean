module

public import Proofs.KreissStrict

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Kreiss
variable {z w : ℂ} {U V W : Mat n}

theorem continuous_form (v : Vec n) : Continuous fun U : Mat n => form U v := by
  simp only [form_eq]
  exact continuous_const.inner (𝕜 := ℝ) (applyVector (ι := Fin n) v).continuous

theorem closed_metrics (n : ℕ) (H : ℝ) :
    IsClosed {p : Mat n × Mat n | metricBounds p.2 H ∧ dissipative p.1 p.2} := by
  unfold metricBounds dissipative
  simp only [ofPred_and,ofPred_forall]
  apply IsClosed.inter
  · apply IsClosed.inter
    · exact isClosed_eq continuous_snd.matrix_conjTranspose continuous_snd
    apply isClosed_iInter
    intro v
    have hc := (continuous_form v).comp (continuous_snd (X := Mat n))
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  apply isClosed_iInter
  intro v
  exact isClosed_le ((continuous_form v).comp
    ((continuous_fst.matrix_conjTranspose.mul continuous_snd).add
      (continuous_snd.mul continuous_fst))) continuous_const

theorem stable.metric [NeZero n] (hs : stable X K) (hk : 0 < K) :
    ∃ U, metricBounds U (cost n K) ∧ dissipative X U := by
  let e := fun i : ℕ => 1 / ((i:ℝ)+1)
  have he (i : ℕ) : 0 < e i := by unfold e; positivity
  have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose W hw hm hd using fun i =>
    strict_metric (hs.shifted (z := e i) (he i).le) hk (fun _ => hs.strict hk (he i))
  obtain ⟨U,_,φ,hφ,hu⟩ := (isCompact_closedBall (0 : Mat n) (cost n K)).tendsto_subseq
    (x := W) (fun i => by rw [Metric.mem_closedBall,dist_zero_right];exact hw i)
  have hv : Tendsto (fun i => shift X (e (φ i))) atTop (𝓝 X) := by
    have h := (hl.comp hφ.tendsto_atTop).smul_const (1 : Mat n)
    simpa [shift,Complex.coe_smul] using (tendsto_const_nhds (x := X)).sub h
  exact ⟨U,(closed_metrics n _).mem_of_tendsto (hv.prodMk_nhds hu)
    (Eventually.of_forall fun i => ⟨hm _,hd _⟩)⟩

end Kreiss

namespace Support

theorem kreissMetric (n : ℕ) (K : ℝ) (hn : 0 < n) (hk : 0 < K) :
    ∃ H > (0 : ℝ), ∀ B : Mat n, (∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • B)‖ ≤ K) →
      ∃ P, metricBounds P H ∧ dissipative B P := by
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨Kreiss.cost n K,zero_lt_one.trans_le (Kreiss.cost_one _ hk),?_⟩
  intro B hB
  exact Kreiss.stable.metric hB hk
end Support
end Crossing
