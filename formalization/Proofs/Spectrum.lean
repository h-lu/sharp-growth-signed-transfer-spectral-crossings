module

public import Proofs.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {B : Mat n} {v : Fin n → ℂ}

theorem labels.limit {s : ℕ → Mat n} {u : ℕ → Fin n → ℂ}
    (hs : Tendsto s atTop (𝓝 B)) (hu : Tendsto u atTop (𝓝 v))
    (hl : ∀ k, labels (s k) (u k)) : labels B v := by
  rw [labels_iff_det]
  intro z
  have hd : Continuous (fun A : Mat n => (z • (1 : Mat n) - A).det) :=
    (continuous_const.sub continuous_id).matrix_det
  have hp : Continuous (fun w : Fin n → ℂ => ∏ i, (z - w i)) := by fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq ((hd.tendsto _).comp hs) ((hp.tendsto _).comp hu)
    (Eventually.of_forall fun k => labels_iff_det.mp (hl k) z)

theorem labels.subsequence {s : ℕ → Mat n} {u : ℕ → Fin n → ℂ}
    (hs : Tendsto s atTop (𝓝 B)) (hl : ∀ k, labels (s k) (u k)) :
    ∃ v, labels B v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  have hbd : ∀ᶠ k in atTop, u k ∈ Metric.closedBall (0 : Fin n → ℂ) (‖B‖+1) := by
    filter_upwards [hs.norm.eventually_lt_const (lt_add_one ‖B‖)] with k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hl k).norm_le.trans hk.le
  obtain ⟨w,_,φ,hφ,h⟩ := (isCompact_closedBall _ _).tendsto_subseq' hbd.frequently
  exact ⟨w, labels.limit (hs.comp hφ.tendsto_atTop) h (fun k => hl _), φ,hφ,h⟩

theorem continuous_alpha {i : ℕ} (hi : i < n) :
    Continuous (fun A : Mat n => alpha A i) := by
  rw [continuous_iff_continuousAt]
  intro A
  apply tendsto_of_subseq_tendsto
  intro s hs
  choose u hu ho using fun k => ordered_labels (s k)
  obtain ⟨v,hv,φ,hφ,ht⟩ := labels.subsequence hs hu
  have hreal : ∀ j, Tendsto (fun k => (u (φ k) j).re) atTop (𝓝 (v j).re) :=
    fun j => (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp ht j)
  have hv' : Antitone (fun j => (v j).re) := by
    intro i j hij
    exact le_of_tendsto_of_tendsto' (hreal j) (hreal i) (fun k => ho _ hij)
  let j : Fin n := ⟨i,hi⟩
  refine ⟨φ, ?_⟩
  change Tendsto (fun k => alpha (s (φ k)) j) atTop (𝓝 (alpha A j))
  rw [hv.alpha_eq hv' j]
  exact (hreal j).congr' (Eventually.of_forall fun k => ((hu _).alpha_eq (ho _) j).symm)

theorem sigma_eq_prefix (j : ℕ) (B : Mat n) :
    sigma j B = ∑ i : Fin n with i.val < j, alpha B i := by
  obtain ⟨v,hv,ho⟩ := ordered_labels B
  rw [sigma, hv.parts_eq ho, List.sum_take_ofFn]
  exact Finset.sum_congr rfl fun i _ => (hv.alpha_eq ho i).symm

theorem continuous_sigma (n j : ℕ) : Continuous (sigma (n := n) j) := by
  simp_rw [show sigma (n := n) j =
      fun B => ∑ i : Fin n with i.val < j, alpha B i from funext (sigma_eq_prefix j)]
  exact continuous_finsetSum _ (fun i _ => continuous_alpha i.isLt)

namespace Support
theorem orderedSpectrum {n : ℕ} (B : Mat n) :
    (roots B).card = n ∧ (parts B).length = n ∧
    (∀ i < n, Continuous (fun Y : Mat n => alpha Y i)) ∧
    (∀ j, Continuous (sigma (n := n) j)) := by
  exact ⟨roots_card B, parts_length B, fun _ hi => continuous_alpha hi, continuous_sigma n⟩
end Support
end Crossing

