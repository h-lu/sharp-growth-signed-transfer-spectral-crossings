module

public import Proofs.Sigma
public import Proofs.LoopRoots

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
section Selection
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def selectMat (s : ι → κ) : Matrix ι κ ℂ := (1 : Matrix κ κ ℂ).submatrix s (Equiv.refl κ)

omit [Fintype ι] [DecidableEq ι] in
theorem select_mul (s : ι → κ) (A : Matrix κ κ ℂ) :
    selectMat s * A = A.submatrix s id :=
  one_submatrix_mul s (Equiv.refl κ) A

omit [Fintype ι] [DecidableEq ι] in
theorem mul_select (s : ι → κ) (A : Matrix ι κ ℂ) :
    A * (selectMat s)ᴴ = A.submatrix id s := by
  rw [selectMat,conjTranspose_submatrix,conjTranspose_one]
  exact mul_submatrix_one (Equiv.refl κ) s A

theorem select_norm [Nonempty ι] {s : ι → κ} (hs : Function.Injective s) : ‖selectMat s‖ = 1 := by
  have he : selectMat s * (selectMat s)ᴴ = 1 := by
    rw [mul_select]
    exact submatrix_one _ hs
  have h := l2_opNorm_conjTranspose_mul_self (selectMat s)ᴴ
  rw [conjTranspose_conjTranspose,he,l2_opNorm_conjTranspose,norm_one] at h
  nlinarith [norm_nonneg (selectMat s)]

theorem norm_minor [Nonempty ι] (A : Matrix κ κ ℂ) {s t : ι → κ}
    (hs : Function.Injective s) (ht : Function.Injective t) :
    ‖A.submatrix s t‖ ≤ ‖A‖ := by
  have he : A.submatrix s t = selectMat s * A * (selectMat t)ᴴ := by
    rw [mul_select,select_mul]; rfl
  rw [he]
  apply le_trans (l2_opNorm_mul _ _)
  rw [l2_opNorm_conjTranspose,select_norm ht,mul_one]
  simpa [select_norm hs] using l2_opNorm_mul (selectMat s) A
end Selection

namespace Border
variable {n j : ℕ} {A B : Mat n} {z w : ℂ} {v : Vec n}

def lower (z : ℂ) (v : Vec n) (A : Mat n) : Mat (n+1) :=
  Matrix.of (Fin.cons (Fin.cons z (fun _ => 0)) (fun i => Fin.cons (v i) (A i)))

@[simp] theorem lower00 (z : ℂ) (v : Vec n) (A : Mat n) : lower z v A 0 0 = z := rfl
@[simp] theorem lower0s (z : ℂ) (v : Vec n) (A : Mat n) (j : Fin n) :
    lower z v A 0 j.succ = 0 := by simp [lower]
@[simp] theorem lowers0 (z : ℂ) (v : Vec n) (A : Mat n) (i : Fin n) :
    lower z v A i.succ 0 = v i := by simp [lower]
@[simp] theorem lowerss (z : ℂ) (v : Vec n) (A : Mat n) (i j : Fin n) :
    lower z v A i.succ j.succ = A i j := by simp [lower]

def enlarge (z : ℂ) (A : Mat n) := lower z 0 A

theorem lower_det (z : ℂ) (v : Vec n) (A : Mat n) :
    (lower z v A).det = z * A.det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have he : (lower z v A).submatrix Fin.succ Fin.succ = A := by
    ext; simp
  simp [he]

theorem lower_sub (z w : ℂ) (A : Mat n) :
    z • (1 : Mat (n+1)) - enlarge w A = enlarge (z-w) (z • (1 : Mat n) - A) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [enlarge,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

theorem enlarge_labels {u : Fin n → ℂ} (h : labels A u) (z : ℂ) :
    labels (enlarge z A) (Fin.cons z u) := by
  rw [labels_iff_det]
  intro y
  rw [lower_sub,enlarge,lower_det,(labels_iff_det.mp h) y,Fin.prod_univ_succ]
  simp

theorem enlarge_roots (z : ℂ) (A : Mat n) : roots (enlarge z A) = z ::ₘ roots A := by
  obtain ⟨u,hu⟩ := labels_exists A
  rw [← enlarge_labels hu z,← hu,tuple_multiset,tuple_multiset]
  simp [List.ofFn_succ]


theorem enlarge_high (A : Mat n) (hj : j ≤ n) (hz : ‖A‖ ≤ z.re) :
    sigma (j+1) (enlarge z A) = z.re + sigma j A := by
  obtain ⟨u,hu,ho⟩ := ordered_labels A
  let v : Fin (n+1) → ℂ := Fin.cons z u
  have hv : Antitone (fun i => (v i).re) := by
    intro i k h
    cases i using Fin.cases <;> cases k using Fin.cases
    · exact le_rfl
    · rename_i k
      simpa [v] using ((Complex.re_le_norm (u k)).trans ((norm_root_le (hu.mem k)).trans hz))
    · exact ((Fin.succ_pos _).not_ge h).elim
    · simpa [v] using ho (Fin.succ_le_succ_iff.mp h)
  rw [(enlarge_labels hu z).sigma_eq hv (Nat.succ_le_succ hj),hu.sigma_eq ho hj,
    Fin.sum_univ_succ]
  change (v 0).re +
    (∑ i : Fin j, (v (Fin.castLE hj i).succ).re) = _
  simp [v]

theorem enlarge_low (A : Mat n) (hj : j ≤ n) (hz : z.re ≤ -‖A‖) :
    sigma j (enlarge z A) = sigma j A := by
  obtain ⟨u,hu,ho⟩ := ordered_labels A
  let v : Fin (n+1) → ℂ := Fin.snoc u z
  have hl : labels (enlarge z A) v := by
    rw [labels,← enlarge_labels hu z,tuple_multiset,tuple_multiset]
    rw [List.ofFn_succ',List.ofFn_succ]
    simp only [v,Fin.snoc_castSucc,Fin.snoc_last,Fin.cons_zero,Fin.cons_succ,List.concat_eq_append]
    exact Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₂ := [z]))
  have hv : Antitone (fun i => (v i).re) := by
    intro i k h
    cases i using Fin.lastCases <;> cases k using Fin.lastCases
    · exact le_rfl
    · exact ((Fin.castSucc_lt_last _).not_ge h).elim
    · rename_i i
      have hb := (Complex.abs_re_le_norm (u i)).trans (norm_root_le (hu.mem i))
      simp only [v,Fin.snoc_last,Fin.snoc_castSucc]
      linarith [(abs_le.mp hb).1]
    · simpa [v] using ho (Fin.castSucc_le_castSucc_iff.mp h)
  rw [hl.sigma_eq hv (Nat.le_succ_of_le hj),hu.sigma_eq ho hj]
  apply Finset.sum_congr rfl
  intro i _
  change (v (Fin.castLE hj i).castSucc).re = _
  unfold v
  rw [Fin.snoc_castSucc]

theorem enlarge_cap {m : ℕ} {ρ : ℝ} (ha : diskCap m ρ A) (hm : 1 ≤ m)
    (hz : ‖A‖+2*ρ < ‖z‖) : diskCap m ρ (enlarge z A) := by
  intro y
  rw [enlarge_roots]
  by_cases h : ‖z-y‖ ≤ ρ
  · have he : (roots A).filter (fun w => ‖w-y‖ ≤ ρ) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro w hw
      obtain ⟨hw,hw'⟩ := Multiset.mem_filter.mp hw
      linarith [norm_sub_le_norm_sub_add_norm_sub z y w,norm_sub_rev y w,
        norm_root_le hw,norm_le_norm_sub_add z w]
    rw [Multiset.filter_cons_of_pos (p := fun w => ‖w-y‖ ≤ ρ) (a := z) _ h,he]
    simpa
  · rw [Multiset.filter_cons_of_neg (p := fun w => ‖w-y‖ ≤ ρ) (a := z) _ h]
    exact ha y

end Border
end Crossing
