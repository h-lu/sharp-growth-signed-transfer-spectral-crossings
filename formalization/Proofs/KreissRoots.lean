module

public import Proofs.KreissFactors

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

open Spectral
variable {l : List ℂ}

def kill (X : Mat n) (l : List ℂ) :=
  Polynomial.aeval X (((l : Multiset ℂ).map fun w => Polynomial.X - Polynomial.C w).prod)

theorem kill_nil (X : Mat n) : kill X [] = 1 := by simp [kill]

theorem kill_cons (X : Mat n) (z : ℂ) (l : List ℂ) :
    kill X (z::l) = shift X z * kill X l := by
  simp only [kill,show ((z::l) : Multiset ℂ) = z ::ₘ (l : Multiset ℂ) from rfl,Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,
    Polynomial.aeval_X,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,shift]

theorem ordered_roots (X : Mat n) :
    ∃ l : List ℂ, l.length = n ∧ (∀ z ∈ l, z ∈ roots X) ∧
      List.Pairwise (fun z w => w.re ≤ z.re) l ∧ kill X l = 0 := by
  let o := fun z w : ℂ => decide (w.re ≤ z.re)
  let l := (roots X).toList.mergeSort o
  have he : (l : Multiset ℂ) = roots X :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)
  refine ⟨l,by rw [← Multiset.coe_card,he,roots_card],?_,?_,?_⟩
  · intro z hz
    rw [← he]
    exact hz
  · have trans (a b c : ℂ) : o a b = true → o b c = true → o a c = true := by
      simp only [o,decide_eq_true_eq]
      exact fun h₁ h₂ => h₂.trans h₁
    have total (a b : ℂ) : (o a b || o b a) = true := by simp [o,le_total]
    simpa only [l,o,decide_eq_true_eq] using List.pairwise_mergeSort trans total (roots X).toList
  rw [kill,he,roots,← (IsAlgClosed.splits _).eq_prod_roots_of_monic X.charpoly_monic,
    aeval_self_charpoly]

theorem commute_kill (hc : Commute X U) (l : List ℂ) : Commute (kill X l) U := by
  induction l with
  | nil => rw [kill_nil]; exact Commute.one_left _
  | cons z l ih =>
    rw [kill_cons]
    exact (hc.sub_left ((Commute.one_left _).smul_left z)).mul_left ih

theorem kill_tail (hu : (shift X (-conj z)).det ≠ 0) (hv : act (kill X (z::l)) v = 0) :
    act (kill X l) (act (factor X z) v) = 0 := by
  let U := shift X (-conj z)
  have hh := commute_kill (factor_comm hu) l
  have he : U * (kill X l * factor X z) = kill X (z::l) := by
    rw [hh.eq,← mul_assoc,factor_eq hu,kill_cons]
  have hi := nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu)
  rw [← act_mul,← act_one (act _ v),← hi,act_mul,← act_mul U,he,hv,act_zero]

end Kreiss
end Crossing
