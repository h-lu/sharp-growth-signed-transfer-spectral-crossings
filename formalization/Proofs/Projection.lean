module

public import Proofs.GenSpaces
public import Proofs.Twist

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}

open Polynomial

def selectPoly (z : ℂ) (l : List ℂ) : Polynomial ℂ :=
  (l.map fun u => if u = z then 1 else C (z-u)⁻¹ * (Polynomial.X - C u)).prod

theorem select_eval (z : ℂ) (l : List ℂ) : (selectPoly z l).eval z = 1 := by
  induction l with
  | nil => simp [selectPoly]
  | cons u l ih =>
    unfold selectPoly at *
    rw [List.map_cons, List.prod_cons, eval_mul, ih, mul_one]
    split
    · exact eval_one
    next h => rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h))]

theorem select_dvd (h : w ≠ z) (l : List ℂ) :
    (Polynomial.X - C w) ^ l.count w ∣ selectPoly z l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    unfold selectPoly at *
    rw [List.map_cons, List.prod_cons]
    by_cases hw : u = w
    · subst u
      rw [List.count_cons_self, pow_succ', ite_eq_right h]
      exact mul_dvd_mul (dvd_mul_left _ _) ih
    · rw [List.count_cons_of_ne hw]
      exact dvd_mul_of_dvd_right ih _

theorem select_mat (z : ℂ) (Y : Mat n) :
    rootProjector Y z = 1 - (1 - aeval Y (selectPoly z (roots Y).toList))^n := by
  rw [rootProjector, selectPoly, map_list_prod, List.map_map]
  congr 6
  funext u
  simp only [Function.comp_apply]
  split
  · rw [map_one]
  · rw [map_mul, aeval_C, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem annihilate {d : ℕ} {p : Polynomial ℂ} (hd : (Polynomial.X - C w)^d ∣ p)
    (hv : act ((Y-w • 1)^d) v = 0) : act (aeval Y p) v = 0 := by
  obtain ⟨q,rfl⟩ := hd
  rw [mul_comm, map_mul, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, act_mul, hv, act_zero]

theorem root_self (hv : v ∈ space Y z) : act (rootProjector Y z) v = v := by
  have h : Polynomial.X - C z ∣ 1 - selectPoly z (roots Y).toList := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_one, select_eval, sub_self]
  have hi := annihilate (pow_dvd_pow_of_dvd h n) (space_iff.mp hv)
  rw [map_pow, map_sub, map_one] at hi
  rw [select_mat, act_sub, act_one, hi, sub_zero]

theorem root_other (h : w ≠ z) (hv : v ∈ space Y w) :
    act (rootProjector Y z) v = 0 := by
  have hd := select_dvd h (roots Y).toList
  rw [← Multiset.coe_count,Multiset.coe_toList] at hd
  have hi := annihilate hd (kill hv)
  rw [select_mat, act_sub, act_one, act_pow_fixed (by rw [act_sub,act_one,hi,sub_zero]), sub_self]


end Spectral
open Spectral
namespace Support
theorem spectralProjection {n : ℕ} (Y : Mat n) (V : Set ℂ) (z : ℂ) (v : Vec n)
    (hz : z ∈ roots Y) (hv : act ((Y-z • (1 : Mat n))^n) v = 0) :
    (z ∈ V → act (projector Y V) v = v) ∧ (z ∉ V → act (projector Y V) v = 0) := by
  have hv' := space_iff.mpr hv
  rw [projector, act_sum]
  constructor
  · intro hm
    rw [Finset.sum_eq_single_of_mem z (by simp [inRegion, hz, hm]) (fun u _ hu =>
      root_other hu.symm hv'), root_self hv']
  · intro hm
    apply Finset.sum_eq_zero
    intro u hu
    apply root_other _ hv'
    rintro rfl
    simp [inRegion, hm] at hu

end Support

namespace Spectral
variable {n : ℕ} {Y : Mat n} {z : ℂ} {v : Vec n}

theorem project (s : Set ℂ) [Decidable (z ∈ s)] (hz : z ∈ roots Y) (hv : v ∈ space Y z) :
    act (projector Y s) v = if z ∈ s then v else 0 := by
  have h := Support.spectralProjection _ s _ _ hz (space_iff.mp hv)
  split
  · exact h.1 ‹_›
  · exact h.2 ‹_›

theorem comm (Y : Mat n) (s : Set ℂ) :
    projector Y s * Y = Y * projector Y s := by
  classical
  apply test Y
  intro z hz v hv
  have hy : act Y v ∈ space Y z := by rw [← op_act]; exact invariant Y z v hv
  rw [act_mul,act_mul,project s hz hv,project s hz hy]
  split
  · rfl
  · rw [act_zero]

theorem mul (Y : Mat n) (s t : Set ℂ) :
    projector Y s * projector Y t = projector Y (s ∩ t) := by
  classical
  apply test Y
  intro z hz v hv
  rw [act_mul, project t hz hv, project _ hz hv]
  by_cases ht : z ∈ t
  · simp [ht, project s hz hv]
  · simp [ht, act_zero]

theorem idem (Y : Mat n) (s : Set ℂ) :
    projector Y s * projector Y s = projector Y s := by rw [mul,inter_self]

theorem disjoint (Y : Mat n) {s t : Set ℂ} (h : ∀ z ∈ roots Y, z ∈ s → z ∉ t) :
    projector Y s * projector Y t = 0 := by
  classical
  rw [mul]
  apply test Y
  intro z hz v hv
  rw [project _ hz hv,zero_act,ite_eq_right (fun he => h _ hz he.1 he.2)]

theorem total {ι : Type} (Y : Mat n) (I : Finset ι) (f : ι → Set ℂ)
    (h : ∀ z ∈ roots Y, ∃! i, i ∈ I ∧ z ∈ f i) :
    ∑ i ∈ I, projector Y (f i) = 1 := by
  classical
  apply test Y
  intro z hz v hv
  obtain ⟨i,⟨hi,hm⟩,hu⟩ := h z hz
  rw [act_one,act_sum,Finset.sum_eq_single_of_mem i hi, project _ hz hv, ite_eq_left hm]
  intro j hj hne
  rw [project _ hz hv, ite_eq_right (fun h' => hne (hu j ⟨hj,h'⟩))]

end Spectral
end Crossing

