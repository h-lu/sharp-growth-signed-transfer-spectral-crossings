module

public import Proofs.Resolvent

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

open Polynomial

def pencil (B : Mat n) (w : ℂ) := w • (1 : Mat n) - B
def adj (B : Mat n) (w : ℂ) := (pencil B w).adjugate
def polyAdj (B : Mat n) := B.charmatrix.adjugate

theorem eval_adj (B : Mat n) (i j : Fin n) (w : ℂ) :
    (polyAdj B i j).eval w = adj B w i j := by
  have he : (evalRingHom w).mapMatrix B.charmatrix = pencil B w := by
    ext a b
    change (B.charmatrix a b).eval w = _
    by_cases h : a = b
    · subst b; simp [Matrix.charmatrix_apply_eq,pencil]
    · simp [pencil,h]
  have h := (evalRingHom w).map_adjugate B.charmatrix
  rw [he] at h
  exact congrArg (fun A => A i j) h

theorem adj_coeff_eq (B : Mat n) (i j : Fin n) (k : ℕ) :
    (polyAdj B i j).coeff k - ∑ l, (polyAdj B i l).coeff (k+1) * B l j =
      B.charpoly.coeff (k+1) * (1 : Mat n) i j := by
  have h : B.charmatrix = Matrix.diagonal (fun _ => X) - B.map C := rfl
  have ht : polyAdj B * B.charmatrix = B.charpoly • 1 := Matrix.adjugate_mul _
  rw [h, Matrix.mul_sub] at ht
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ[X] => (A i j).coeff (k+1)) ht
  rw [Matrix.sub_apply, Matrix.mul_diagonal, coeff_sub, coeff_mul_X, Matrix.mul_apply,
    finsetSum_coeff,Matrix.smul_apply, smul_eq_mul] at hh
  simp only [Matrix.map_apply,coeff_mul_C] at hh
  by_cases hij : i = j
  · subst j; simpa using hh
  · simpa [hij] using hh

theorem polyAdj_lt (B : Mat n) (i j : Fin n) : (polyAdj B i j).natDegree < n := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨q,_,hq⟩ := Finset.exists_max_image Finset.univ
    (fun k => (polyAdj B i k).natDegree) Finset.univ_nonempty
  let k := (polyAdj B i q).natDegree
  apply lt_of_le_of_lt (hq j (Finset.mem_univ _))
  by_contra! hk
  have hn : B.charpoly.natDegree < k+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_of_le hk
  have he : ∀ l, (polyAdj B i l).coeff (k+1) = 0 := fun l =>
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hq l (Finset.mem_univ _)))
  have h := adj_coeff_eq B i q k
  simp only [he,coeff_eq_zero_of_natDegree_lt hn,zero_mul,Finset.sum_const_zero, sub_zero] at h
  have hz : polyAdj B i q = 0 := leadingCoeff_eq_zero.mp h
  rw [hz,natDegree_zero] at hk
  exact (Nat.not_le_of_lt (Nat.zero_lt_of_lt i.isLt)) hk

theorem adj_leading (B : Mat n) (i j : Fin n) :
    (polyAdj B i j).coeff (n-1) = (1 : Mat n) i j := by
  have he : ∀ l, (polyAdj B i l).coeff n = 0 :=
    fun l => coeff_eq_zero_of_natDegree_lt (polyAdj_lt B i l)
  have hc := B.charpoly_monic.coeff_natDegree
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at hc
  have h := adj_coeff_eq B i j (n-1)
  rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt)] at h
  simpa only [he,zero_mul,Finset.sum_const_zero,sub_zero,hc,one_mul] using h


theorem deg_adj (B : Mat n) (i j : Fin n) :
    (polyAdj B i j).degree < (Finset.univ (α := Fin n)).card := by
  refine lt_of_le_of_lt degree_le_natDegree ?_
  rw [Finset.card_univ,Fintype.card_fin]
  exact_mod_cast polyAdj_lt B i j

def dropProd (z : Fin n → ℂ) (i : Fin n) (w : ℂ) := ∏ k ∈ Finset.univ.erase i, (w - z k)

theorem adj_identity (B : Mat n) (hz : Function.Injective z) :
    (1 : Mat n) = ∑ i, (dropProd z i (z i))⁻¹ • adj B (z i) := by
  ext a b
  have h := Lagrange.coeff_eq_sum (v := z) (s := Finset.univ) hz.injOn (deg_adj B a b)
  rw [Finset.card_univ,Fintype.card_fin,adj_leading] at h
  rw [h, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.smul_apply,smul_eq_mul,eval_adj,div_eq_inv_mul]; rfl

theorem adj_interpolate (B : Mat n) (hz : Function.Injective z) (w : ℂ) :
    adj B w = ∑ i, (dropProd z i w / dropProd z i (z i)) • adj B (z i) := by
  ext a b
  have h := Lagrange.eq_interpolate (v := z) (s := Finset.univ) hz.injOn (deg_adj B a b)
  rw [← eval_adj,h,Lagrange.interpolate_eq_sum,eval_finsetSum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply,smul_eq_mul, eval_mul, eval_C, eval_prod, eval_sub,
    eval_X,eval_adj,dropProd]
  ring

def slot (B Y : Mat n) (η : ℝ) (w : ℂ) := ((η:ℂ)/(pencil B w).det) • adj Y w

theorem slot_self (B : Mat n) (η : ℝ) (w : ℂ) :
    slot B B η w = η • resolvent B w := by
  rw [slot,resolvent,Matrix.inv_def,Ring.inverse_eq_inv,← Complex.coe_smul,smul_smul,div_eq_mul_inv]
  rfl

theorem slot_generator (B Y : Mat n) (η : ℝ) (w : ℂ) :
    w • slot B Y η w - slot B Y η w * Y =
      (((η:ℂ)/(pencil B w).det)*(pencil Y w).det) • (1 : Mat n) := by
  have hi : slot B Y η w * pencil Y w =
      (((η:ℂ)/(pencil B w).det)*(pencil Y w).det) • (1 : Mat n) := by
    rw [slot,smul_mul_assoc,adj,Matrix.adjugate_mul,smul_smul]
  rw [pencil, mul_sub,mul_smul_comm,mul_one] at hi
  exact hi

theorem adj_from_slot (hη : 0 < η) {w : ℂ} (hd : (pencil B w).det ≠ 0) (Y : Mat n) :
    adj Y w = ((pencil B w).det/(η:ℂ)) • slot B Y η w := by
  rw [slot,smul_smul,div_mul_div_cancel₀ (by exact_mod_cast hη.ne' : (η:ℂ) ≠ 0),
    div_self hd,one_smul]

end Adapt
end Crossing
