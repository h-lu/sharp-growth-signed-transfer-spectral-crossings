module

public import Proofs.PassageApproximation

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

namespace Jacobi
variable {J : RMat n} {I H : Index n j} {p q : Fin j}

open scoped Classical
def matchOff (I H : Index n j) (p : Fin j) := ∀ q, q ≠ p → I q = H q

def step (I H : Index n j) := ∃ p, matchOff I H p ∧ Nat.dist (I p).val (H p).val = 1

theorem step.symm (h : step I H) : step H I := by
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,fun q hq => (hp q hq).symm,by rwa [Nat.dist_comm]⟩

theorem step.ne (h : step I H) : I ≠ H := by
  rintro rfl
  obtain ⟨p,_,hp⟩ := h
  simp at hp

theorem perm_ordered {perm : Equiv.Perm (Fin j)}
    (h : ∀ q, q ≠ p → I (perm q) = H q)
    (hd : Nat.dist (I (perm p)).val (H p).val ≤ 1) : perm = 1 := by
  have hm : StrictMono perm := by
    intro a b hab
    apply I.strictMono.lt_iff_lt.mp
    have hn : (I (perm a)).val ≠ (I (perm b)).val :=
      fun h => hab.ne (perm.injective (I.injective (Fin.ext h)))
    have ha : (H a).val < (H b).val := H.strictMono hab
    unfold Nat.dist at hd
    change (I (perm a)).val < (I (perm b)).val
    by_cases he : a = p
    · subst a
      rw [h b hab.ne']
      rw [h b hab.ne'] at hn
      omega
    by_cases he' : b = p
    · subst b
      rw [h a he]
      rw [h a he] at hn
      omega
    rw [h a he,h b he']
    exact ha
  have hm' : StrictMono perm.symm := by
    intro a b hab
    apply hm.lt_iff_lt.mp
    simpa using hab
  exact Equiv.Perm.ext fun a => le_antisymm
    (by simpa using (hm'.le_apply (x := perm a))) hm.le_apply

def shifted (J : RMat n) (I H : Index n j) (p : Fin j) :=
  ((1 : Mat n).submatrix I H).updateCol p (fun q => cx J (I q) (H p))

theorem permutation_term (hj : tridiagonal J) (I H : Index n j) (p : Fin j)
    (perm : Equiv.Perm (Fin j)) (hp : perm ≠ 1) :
    ∏ q, shifted J I H p (perm q) q = 0 := by
  by_contra hn
  have h := Finset.prod_ne_zero_iff.mp hn
  apply hp
  apply perm_ordered (I := I) (H := H) (p := p)
  · intro q hq
    by_contra he
    apply h q (Finset.mem_univ _)
    rw [shifted,Matrix.updateCol_ne hq,Matrix.submatrix_apply,Matrix.one_apply_ne he]
  by_contra! he
  apply h p (Finset.mem_univ _)
  rw [shifted,Matrix.updateCol_self]
  change (J (I (perm p)) (H p) : ℂ) = _
  rw [(hj _ _).2 he,Complex.ofReal_zero]

theorem shifted_det (hj : tridiagonal J) (I H : Index n j) (p : Fin j) :
    (shifted J I H p).det = if matchOff I H p then (J (I p) (H p) : ℂ) else 0 := by
  classical
  rw [Matrix.det_apply',Finset.sum_eq_single (1 : Equiv.Perm (Fin j))]
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    have he : ∏ q ∈ Finset.univ.erase p, shifted J I H p q q =
        ∏ q ∈ Finset.univ.erase p, (if I q = H q then (1:ℂ) else 0) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [shifted,updateCol_ne (Finset.mem_erase.mp hq).1,submatrix_apply,Matrix.one_apply]
    rw [he,Finset.prod_boole,shifted,updateCol_self]
    simp [matchOff,cx]
    congr 1
  · intro perm _ hp
    rw [permutation_term hj I H p perm hp,mul_zero]
  simp

theorem formula (hj : tridiagonal J) (I H : Index n j) :
    additive j (cx J) I H =
      ∑ p, if matchOff I H p then (J (I p) (H p) : ℂ) else 0 := by
  classical
  rw [additive_eq]
  have h := (getEntry I H).hasFDerivAt.comp_hasDerivAt 0 (wedge_deriv j (cx J))
  have hd := det_deriv_columns ((minorMap I H).hasFDerivAt.comp_hasDerivAt 0
    (deriv_shift_one (cx J)))
  simp only [Function.comp_apply,zero_smul,add_zero] at hd
  exact (h.unique hd).trans (Finset.sum_congr rfl fun p _ => shifted_det hj I H p)

end Jacobi
end Crossing

