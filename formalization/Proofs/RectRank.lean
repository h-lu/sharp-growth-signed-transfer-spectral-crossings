module

public import Proofs.KernelDistance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A : Matrix ι κ ℂ}

open scoped ComplexOrder
omit [DecidableEq ι] in
theorem rank_euclid (A : Matrix ι κ ℂ) : A.rank =
    Module.finrank ℂ (Matrix.toEuclideanLin A).range := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.rank_eq_finrank_range_toLin A
    (EuclideanSpace.basisFun ι ℂ).toBasis (EuclideanSpace.basisFun κ ℂ).toBasis]

omit [DecidableEq ι] in
theorem action_injective (hd : 0 < δ) (h : ∀ v, δ*‖v‖ ≤ ‖act A v‖) :
    Function.Injective (Matrix.toEuclideanLin A) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  by_contra hn
  have hp := (mul_pos hd (norm_pos_iff.mpr hn)).trans_le (h v)
  rw [act,hv,norm_zero] at hp
  exact lt_irrefl _ hp

omit [DecidableEq ι] in
theorem rank_of_lower (hd : 0 < δ) (h : ∀ v, δ*‖v‖ ≤ ‖act A v‖) :
    A.rank = Fintype.card κ := by
  rw [rank_euclid,LinearMap.finrank_range_of_inj (action_injective hd h)]
  simp

omit [DecidableEq ι] in
theorem rank_surjective (h : A.rank = Fintype.card ι) :
    Function.Surjective (Matrix.toEuclideanLin A) := by
  apply LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
  rw [← rank_euclid,h]
  simp

theorem det_of_rank {X : Matrix ι ι ℂ} (h : X.rank = Fintype.card ι) : X.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr h)))

theorem dual_lower (_hd : 0 < δ) (h : ∀ v, δ*‖v‖ ≤ ‖act Aᴴ v‖) (v : Vect ι) :
    δ * ‖act Aᴴ v‖ ≤ ‖act A (act Aᴴ v)‖ := by
  by_cases hv : v = 0
  · simp [hv,act]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  calc
    _ = δ * ‖v‖ * ‖act Aᴴ v‖ := by ring
    _ ≤ ‖act Aᴴ v‖^2 := by rw [sq];exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = ‖inner ℂ v (act A (act Aᴴ v))‖ := by
      rw [act,act,← LinearMap.adjoint_inner_left,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        inner_self_eq_norm_sq_to_K]
      simp
    _ ≤ _ := norm_inner_le_norm _ _

end
open scoped ComplexOrder

theorem maximalRank.rank (h : maximalRank Z I J δ) (hd : 0 < δ) :
    (rect Z I J).rank = min I.card J.card := by
  unfold maximalRank at h
  dsimp only at h
  split at h
  · rename_i hh
    simpa only [Matrix.rank_conjTranspose,Fintype.card_coe,min_eq_left hh] using rank_of_lower hd h
  rename_i hh
  simpa only [Fintype.card_coe,min_eq_right (le_of_not_ge hh)] using rank_of_lower hd h

theorem maximalRank.tall (h : maximalRank Z I J δ) (hd : 0 < δ) (hc : J.card ≤ I.card)
    (v : Vect J) : δ * ‖v‖ ≤ ‖act (rect Z I J) v‖ := by
  have hr := h.rank hd
  unfold maximalRank at h
  dsimp only at h
  split at h
  · have hs : (rect Z I J)ᴴ.rank = Fintype.card J := by
      rw [Matrix.rank_conjTranspose,hr,min_eq_right hc,Fintype.card_coe]
    obtain ⟨u,rfl⟩ := rank_surjective hs v
    exact dual_lower hd h u
  exact h v

theorem maximalRank.solve (h : maximalRank Z I J δ) (hd : 0 < δ) (hc : I.card ≤ J.card)
    (v : Vect I) : ∃ u : Vect I, act (rect Z I J) (act (rect Z I J)ᴴ u) = v ∧
      δ * ‖act (rect Z I J)ᴴ u‖ ≤ ‖v‖ := by
  have hr := h.rank hd
  have hs : (rect Z I J * (rect Z I J)ᴴ).rank = Fintype.card I := by
    rw [Matrix.rank_self_mul_conjTranspose,hr,min_eq_left hc,Fintype.card_coe]
  obtain ⟨u,hu⟩ := rank_surjective hs v
  change act _ _ = _ at hu
  rw [act_mul] at hu
  refine ⟨u,hu,?_⟩
  rw [← hu]
  exact dual_lower hd (by simpa only [maximalRank,ite_eq_left hc] using h) u

end Crossing

