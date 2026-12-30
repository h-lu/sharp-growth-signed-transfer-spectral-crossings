module

public import Proofs.Orbit
public import Crossing.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}

def op (n : ℕ) : Mat n ≃ₐ[ℂ] Module.End ℂ (Vec n) :=
  Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

theorem op_act (Y : Mat n) (v : Vec n) : op n Y v = act Y v := by
  change _ = Matrix.toEuclideanLin Y v
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

def space (Y : Mat n) (z : ℂ) := (op n Y).maxGenEigenspace z

theorem dimension (Y : Mat n) (z : ℂ) :
    Module.finrank ℂ (space Y z) = (roots Y).count z := by
  rw [space, LinearMap.finrank_maxGenEigenspace_eq, roots, Polynomial.count_roots]
  rw [show LinearMap.charpoly (op n Y) = Y.charpoly from Matrix.charpoly_toLin Y
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis]

theorem space_iff : v ∈ space Y z ↔ act ((Y - z • 1)^n) v = 0 := by
  rw [space, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    finrank_euclideanSpace, Fintype.card_fin, Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker, ← op_act, map_pow, map_sub, map_smul, map_one]

theorem invariant (Y : Mat n) (z : ℂ) : ∀ v ∈ space Y z, op n Y v ∈ space Y z :=
  fun _ h => Module.End.mapsTo_genEigenspace_of_comm (Commute.refl (op n Y)) z ⊤ h

theorem kill (h : v ∈ space Y z) :
    act ((Y - z • 1)^((roots Y).count z)) v = 0 := by
  let f : Module.End ℂ (space Y z) := (op n Y).restrict (invariant Y z)
  have hm : (⟨v,h⟩ : space Y z) ∈ f.maxGenEigenspace z := by
    change _ ∈ f.genEigenspace z ⊤
    unfold f
    rw [Module.End.genEigenspace_restrict]
    exact h
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, dimension] at hm
  unfold f at hm
  rw [Module.End.genEigenspace_restrict, Submodule.mem_comap,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hm
  rw [← op_act, map_pow, map_sub, map_smul, map_one]
  exact hm

theorem span (Y : Mat n) (p : Submodule ℂ (Vec n))
    (h : ∀ z ∈ roots Y, space Y z ≤ p) : p = ⊤ := by
  apply top_unique
  rw [← Module.End.iSup_maxGenEigenspace_eq_top (op n Y)]
  apply iSup_le
  intro z
  by_cases hz : z ∈ roots Y
  · exact h z hz
  have h0 : space Y z = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [dimension, Multiset.count_eq_zero_of_notMem hz])
  exact h0.le.trans bot_le

theorem test (Y : Mat n) (h : ∀ z ∈ roots Y, ∀ v ∈ space Y z, act X v = act Z v) :
    X = Z := by
  apply (op n).injective
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply span Y
  intro z hz v hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, op_act, op_act, h z hz v hv, sub_self]


theorem act_smul (a : ℂ) (Y : Mat n) (v : Vec n) : act (a • Y) v = a • act Y v := by
  rw [← op_act, map_smul, LinearMap.smul_apply, op_act]

theorem act_sum {ι : Type} (I : Finset ι) (f : ι → Mat n) (v : Vec n) :
    act (∑ i ∈ I, f i) v = ∑ i ∈ I, act (f i) v := by
  simp only [← op_act, map_sum, LinearMap.sum_apply]

theorem zero_act (v : Vec n) : act (0 : Mat n) v = 0 := by
  rw [← op_act, map_zero, LinearMap.zero_apply]

theorem act_pow_fixed (h : act Y v = v) (k : ℕ) : act (Y^k) v = v := by
  induction k with
  | zero => rw [pow_zero, act_one]
  | succ k hk => rw [pow_succ, act_mul, h, hk]

theorem eigen_mem (he : act Y v = z • v) : v ∈ space Y z := by
  apply (show Module.End.eigenspace (op n Y) z ≤ space Y z from
    Module.End.eigenspace_le_maxGenEigenspace)
  exact Module.End.mem_eigenspace_iff.mpr ((op_act _ _).trans he)

end Spectral
end Crossing

