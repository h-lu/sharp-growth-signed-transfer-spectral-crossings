module

public import Proofs.RotatePlane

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

theorem cut_commute (hd : G.diag Z = Z) (v : Vec n) (i : ℕ) :
    cutVec (act Z v) (G.part i) = act Z (cutVec v (G.part i)) := by
  ext t
  rw [cut_apply]
  change (if t ∈ G.part i then ∑ j, Z t j * v j else 0) =
    ∑ j, Z t j * cutVec v (G.part i) j
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin n))) (M := ℂ),
    ← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro j _
  rw [cut_apply]
  by_cases h : G.group t = G.group j
  · simp [Groups.mem_part,h]
  simp [Groups.diag_iff.mp hd _ _ h]

theorem Groups.valid.norm_by_groups (hg : G.valid) (v : Vec n) :
    ‖v‖^2 = ∑ i ∈ Finset.range G.count, ‖restrictVec v (G.part i)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← Finset.sum_fiberwise_of_maps_to
    (g := G.group) (t := Finset.range G.count) (fun i _ => Finset.mem_range.mpr (hg.group_lt i))]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_restrict,sq_sqrt (by positivity)];rfl

namespace Passage
variable {ω : ℝ}

theorem scalarFlow_apply (P : Passage n k) (s : ℝ) (v : Vec n) (t : Fin n) :
    act (P.scalarFlow s) v t = exp (s*P.γ (P.G.group t)) • v t := by
  unfold scalarFlow Groups.dilate
  rw [Complex.real_smul]
  exact Matrix.mulVec_diagonal _ _ t

theorem act_scalarFlow (hv : supported (P.G.part i) v) (s : ℝ) :
    act (P.scalarFlow s) v = exp (s*P.γ i) • v := by
  ext t
  rw [scalarFlow_apply,PiLp.smul_apply]
  by_cases ht : t ∈ P.G.part i
  · rw [Groups.mem_part.mp ht]
  rw [hv _ ht,smul_zero,smul_zero]

theorem scalar_part (P : Passage n k) (i : ℕ) (v : Vec n) (s : ℝ) :
    restrictVec (act (P.scalarFlow s) v) (P.G.part i) =
      exp (s*P.γ i) • restrictVec v (P.G.part i) := by
  ext t
  change act (P.scalarFlow s) v t.val = exp (s*P.γ i) • v t.val
  rw [scalarFlow_apply,Groups.group_part t]

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem rotation_norm (hs : P.skew) (v : Vec n) (s : ℝ) : ‖act (P.rotation s) v‖ = ‖v‖ := by
  let : NeZero n := ⟨Nat.ne_of_gt hp.groups.dim_pos⟩
  have hu (t : ℝ) (z : Vec n) : ‖act (P.rotation t) z‖ ≤ ‖z‖ := by
    have h : ‖P.rotation t‖ = 1 :=
      CStarRing.norm_coe_unitary (⟨_,hs.unitary t⟩ : unitary (Mat n))
    exact (norm_act_le _ _).trans (by rw [h,one_mul])
  apply le_antisymm (hu s v)
  have hh := hu (-s) (act (P.rotation s) v)
  rwa [← act_mul,show P.rotation (-s)*P.rotation s = 1 by
    simpa using P.rotation_cancel (-s),act_one] at hh

theorem part_norm (hs : P.skew) (v : Vec n) (s : ℝ) (i : ℕ) :
    ‖restrictVec (act (P.free s) v) (P.G.part i)‖ =
      exp (s*P.γ i) * ‖restrictVec v (P.G.part i)‖ := by
  rw [hp.factor,act_mul,scalar_part,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    ← norm_cut,cut_commute (hp.diagRot _),hp.rotation_norm hs,norm_cut]

end bounded
end Passage
end Crossing
