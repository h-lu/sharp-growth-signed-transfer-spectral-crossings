module

public import Proofs.Matching

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

/-- A real interval covered by finitely many open intervals of radius h has
length less than the sum of their lengths. Only the pigeonhole principle is needed. -/
theorem interval_cover_bound {ι : Type*} [Fintype ι] (d : ι → ℝ) {h R : ℝ} (hh : 0 < h)
    (hc : ∀ x ∈ Icc 0 R, ∃ i, |x-d i| < h) : R < 2*h*Fintype.card ι := by
  by_contra! hR
  let N := Fintype.card ι
  have hm : ∀ k : Fin (N+1), 2*h*k.val ∈ Icc 0 R := by
    intro k
    refine ⟨by positivity, le_trans ?_ hR⟩
    gcongr
    exact Nat.le_of_lt_succ k.isLt
  choose f hf using fun k => hc _ (hm k)
  have sep : ∀ (k l : Fin (N+1)), k < l → f k ≠ f l := by
    intro k l hkl he
    have h := hf k
    rw [he] at h
    have hh' : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val from hkl)
    linarith [mul_le_mul_of_nonneg_left hh' hh.le, (abs_lt.mp h).1, (abs_lt.mp (hf l)).2]
  have hinj : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => sep _ _ h he.symm)
      (le_of_not_gt fun h => sep _ _ h he)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self N h

variable {n : ℕ} {B Y : Mat n} {u : Fin n → ℂ} {h : ℝ}

/-- Along a continuous path, if all eigenvalues remain close to the initial
spectrum, matching with multiplicities costs at most a dimension factor more. -/
theorem pair_along (A : Path n) (hA : ContinuousOn A (Icc 0 1)) (hB : A 0 = B)
    (hY : A 1 = Y) (hh : 0 < h)
    (hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ roots (A t), ∃ w ∈ roots B, ‖z-w‖ < h) :
    paired B Y (2*h*(n*n : ℕ)) := by
  obtain ⟨u,hu⟩ := labels_exists B
  by_cases hn : n = 0
  · subst n
    obtain ⟨v,hv⟩ := labels_exists Y
    exact ⟨u,v,hu,hv,fun i => Fin.elim0 i⟩
  have : NeZero n := ⟨hn⟩
  let d := fun q : Fin n × Fin n => ‖u q.1 - u q.2‖
  have hb : rootCost u Y < 2*h*(n*n : ℕ) := by
    rw [show n*n = Fintype.card (Fin n × Fin n) by simp]
    apply interval_cover_bound d hh
    intro r hr
    have hc := (continuous_rootCost u).comp_continuousOn hA
    have hr' : r ∈ Icc ((rootCost u ∘ A) 0) ((rootCost u ∘ A) 1) := by
      simpa only [Function.comp_apply, hB, hY, rootCost_self hu] using hr
    obtain ⟨t,ht,hrt⟩ := intermediate_value_Icc zero_le_one hc hr'
    obtain ⟨v,hv,he⟩ := rootCost_attained u (A t)
    obtain ⟨i, _,hi⟩ := Finset.exists_max_image Finset.univ
      (fun k => ‖(u - v) k‖) Finset.univ_nonempty
    have heq : r = ‖u i - v i‖ := by
      rw [← hrt, Function.comp_apply, he]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun k => hi k (Finset.mem_univ _))) (norm_le_pi_norm (u - v) i)
    obtain ⟨w,hw,hw'⟩ := hnear t ht _ (hv.mem i)
    rw [← hu] at hw
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hw
    refine ⟨(i,k), ?_⟩
    rw [heq]
    refine (abs_norm_sub_norm_le (u i - v i) (u i - u k)).trans_lt ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hw'
  obtain ⟨v,hv,he⟩ := rootCost_attained u Y
  exact ⟨u,v,hu,hv,fun i => (norm_le_pi_norm (u - v) i).trans (he ▸ hb.le)⟩

end Crossing

