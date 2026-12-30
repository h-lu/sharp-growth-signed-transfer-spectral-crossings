module

public import Proofs.ConjugatePairs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
variable {i j : ℕ} {G : Groups n} {u : Fin n → ℂ} {g : ℝ}
variable {δ M : ℝ} {k l : Fin n}

open scoped Classical


theorem seed_pairs (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ) :
    ∃ X, compatible Finset.univ (poleProject G) column Y X ∧ X.det ≠ 0 ∧ partners G X := by
  obtain ⟨u,hu,ho,hm⟩ := oriented hG hg hy
  let v := fun k => colVec (initial hu) k
  let p := fun k => if first G k then v k else bar (v (mate hG k))
  have hv : ∀ k, act Y (v k) = u k • v k := fun k =>
    eigen_simple hy.2.2.1 (hu.mem k) (initial_mem hu k)
  have hp : ∀ k, p k ∈ space Y (u k) := by
    intro k
    apply eigen_mem
    unfold p
    split
    · exact hv k
    have he := bar_eigen hy.2.1 (hv (mate hG k))
    rw [conj_label hG hg hy.1.2 hy.2.1 hy.2.2.2 hu ho,mate_mate] at he
    exact he
  have hc : compatible Finset.univ (poleProject G) column Y (pack p) := by
    apply col_compatible.mpr
    intro k l
    change act (poleProject G k Y) (p l) = if l = k then p l else 0
    rw [poleProject,project _ (hu.mem l) (hp l)]
    simp only [sector_of_label hG hg hy hu hm]
  refine ⟨pack p,hc,pole_det hc ?_,?_⟩
  · intro k
    change p k ≠ 0
    unfold p
    split
    · exact initial_ne hu k
    exact bar_ne (initial_ne hu _)
  intro k l hne he
  have hk := (hy.2.2.2.either hG he).resolve_left hne
  subst k
  change p (mate hG l) = bar (p l)
  rcases hy.2.2.2.slot hG l with h|h
  · exact (hne h.2).elim
  by_cases hf : first G l <;> simp [p,h.2.2.1,hf]

theorem eigen_action (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hu : labels Y u) (hm : ∀ k, u k ∈ sector G k Y) (k : Fin n) :
    Y * poleProject G k Y = u k • poleProject G k Y := by
  apply test Y
  intro z hz v hv
  rw [←hu, Multiset.mem_map] at hz
  obtain ⟨l,_,rfl⟩ := hz
  rw [act_mul,act_smul,poleProject,project _ (hu.mem l) hv]
  simp only [sector_of_label hG hg hy hu hm]
  split
  next he => subst l; exact eigen_simple hy.2.2.1 (hu.mem k) hv
  rw [act_zero,smul_zero]

theorem sector_columns (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hc : compatible Finset.univ (poleProject G) column Y X)
    (hu : labels Y u) (hm : ∀ k, u k ∈ sector G k Y) (k : Fin n) :
    act Y (colVec X k) = u k • colVec X k := by
  have he : act (poleProject G k Y) (colVec X k) = colVec X k := by
    simpa using col_compatible.mp hc k k
  calc
    _ = act (Y * poleProject G k Y) (colVec X k) := by rw [act_mul,he]
    _ = _ := by rw [eigen_action hG hg hy hu hm,act_smul,he]

theorem sector_aligned (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hc : compatible Finset.univ (poleProject G) column Y X) : aligned G Y X := by
  obtain ⟨u,hu,ho,hm⟩ := oriented hG hg hy
  apply aligned_iff.mpr
  intro i _ k
  rw [bands,project _ (hu.mem k) (eigen_mem (sector_columns hG hg hy hc hu hm k))]
  simp only [band_iff hG hg hy.1.2 i k (hu.alpha_eq ho k)]

theorem sector_diagonal (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hc : compatible Finset.univ (poleProject G) column Y X) (hd : X.det ≠ 0)
    (k l : Fin n) (hne : k ≠ l) : (X⁻¹ * Y * X) k l = 0 := by
  obtain ⟨u,hu,ho,hm⟩ := oriented hG hg hy
  have he : Y * X = X * Matrix.diagonal u := by
    ext i j
    have h := sector_columns hG hg hy hc hu hm j
    rw [← col_mul] at h
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrArg (fun v : Vec n => v i) h
  rw [mul_assoc,he, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.diagonal_apply_ne _ hne]

end Spectral
end Crossing

