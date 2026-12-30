module

public import Proofs.Spectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {u v : Fin n → ℂ} {B : Mat n}

/-- Equality of multisets includes multiplicities and therefore induces a
permutation of any two full enumerations. -/
theorem perm_of_same_values {E : Type*} {f g : Fin n → E}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Equiv.Perm (Fin n), f = g ∘ e := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  have hf := Tuple.monotone_sort f
  have hg := Tuple.monotone_sort g
  rw [tuple_multiset, tuple_multiset] at h
  have hp := ((Tuple.sort f).ofFn_comp_perm f).trans
    ((Multiset.coe_eq_coe.mp h).trans ((Tuple.sort g).ofFn_comp_perm g).symm)
  have he := List.ofFn_injective (List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ hij => hf hij.le))
    (List.pairwise_ofFn.mpr (fun _ _ hij => hg hij.le)) hp)
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), ?_⟩
  funext i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using
    congrFun he ((Tuple.sort f).symm i)

/-- Minimal bottleneck distance on finite complex root lists. -/
def matchCost (u v : Fin n → ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun e : Equiv.Perm (Fin n) => ‖u - v ∘ e‖)

theorem cost_le (u v : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    matchCost u v ≤ ‖u - v ∘ e‖ := Finset.inf'_le _ (Finset.mem_univ e)

theorem cost_attained (u v : Fin n → ℂ) :
    ∃ e : Equiv.Perm (Fin n), matchCost u v = ‖u - v ∘ e‖ := by
  obtain ⟨e,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun e : Equiv.Perm (Fin n) => ‖u - v ∘ e‖)
  exact ⟨e,he⟩

def rootCost (u : Fin n → ℂ) (B : Mat n) : ℝ :=
  matchCost u (labels_exists B).choose

theorem rootCost_eq (u : Fin n → ℂ) (h : labels B v) :
    rootCost u B = matchCost u v := by
  let w := (labels_exists B).choose
  have hw : labels B w := (labels_exists B).choose_spec
  change matchCost u w = matchCost u v
  suffices ∀ v w, labels B v → labels B w → matchCost u v ≤ matchCost u w from
    le_antisymm (this w v hw h) (this v w h hw)
  intro v w hv hw
  obtain ⟨σ,hσ⟩ := perm_of_same_values (show Finset.univ.val.map w = Finset.univ.val.map v from
    Eq.trans hw (Eq.symm hv))
  obtain ⟨e,he⟩ := cost_attained u w
  rw [he,hσ]
  exact cost_le u v (e.trans σ)

theorem continuous_matchCost (u : Fin n → ℂ) : Continuous (matchCost u) := by
  let f := fun (e : Equiv.Perm (Fin n)) (v : Fin n → ℂ) => ‖u - v ∘ e‖
  have hf : ∀ e ∈ Finset.univ, Continuous (f e) := by
    intro e _
    exact (continuous_const.sub (continuous_pi fun i => continuous_apply (e i))).norm
  have he : matchCost u = Finset.univ.inf' Finset.univ_nonempty f := by
    funext v
    rw [Finset.inf'_apply]
    rfl
  rw [he]
  exact Continuous.finset_inf' Finset.univ_nonempty hf

theorem continuous_rootCost (u : Fin n → ℂ) : Continuous (rootCost u) := by
  rw [continuous_iff_continuousAt]
  intro B
  apply tendsto_of_subseq_tendsto
  intro s hs
  choose v hv using fun k => labels_exists (s k)
  obtain ⟨w,hw,φ,hφ,ht⟩ := labels.subsequence hs hv
  refine ⟨φ, ?_⟩
  rw [rootCost_eq u hw]
  exact (((continuous_matchCost u).tendsto w).comp ht).congr'
    (Eventually.of_forall fun k => (rootCost_eq u (hv (φ k))).symm)

theorem rootCost_attained (u : Fin n → ℂ) (B : Mat n) :
    ∃ v, labels B v ∧ rootCost u B = ‖u-v‖ := by
  obtain ⟨v,hv⟩ := labels_exists B
  obtain ⟨e,he⟩ := cost_attained u v
  exact ⟨_, hv.perm e, (rootCost_eq u hv).trans he⟩

theorem rootCost_self (h : labels B u) : rootCost u B = 0 := by
  obtain ⟨v,_,he⟩ := rootCost_attained u B
  refine le_antisymm ?_ (he.symm ▸ norm_nonneg _)
  rw [rootCost_eq _ h]
  simpa using cost_le u u (Equiv.refl _)

end Crossing

