module

public import Proofs.BorderVolume
public import Proofs.LowerOps
public import Proofs.FrozenUpper

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}

open Border

def imaginary (X : Mat n) (K : ℝ) : Prop :=
  ∃ (U V : Mat n) (d : Fin n → ℂ), U*V = 1 ∧ ‖U‖ ≤ K ∧ ‖V‖ ≤ K ∧
    (∀ i, (d i).re = 0) ∧ X*U = U*diagonal d

theorem imaginary.decompose (hi : imaginary X K) :
    ∃ (U : Mat n) (d : Fin n → ℂ), U.det ≠ 0 ∧ ‖U‖ * ‖U⁻¹‖ ≤ K*K ∧
      X = U * diagonal d * U⁻¹ ∧ ∀ i, (d i).re = 0 := by
  obtain ⟨U,V,d,he,hu,hv,hd,hx⟩ := hi
  refine ⟨U,d,det_ne_zero_of_right_inverse he,?_⟩
  rw [inv_eq_right_inv he,← hx,mul_assoc,he,mul_one]
  exact ⟨mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu),rfl,hd⟩

theorem imaginary.zero (hi : imaginary X K) (hj : j ≤ n) : sigma j X = 0 := by
  obtain ⟨U,d,hu,_,he,hd⟩ := hi.decompose
  have h : labels X d := by
    rw [he,labels,roots,charpoly_mul_comm,← mul_assoc,
      nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu),one_mul]
    exact labels_diagonal d
  rw [h.sigma_eq (by intro i l _;simp [hd]) hj]
  simp [hd]

theorem imaginary.enlarge (hi : imaginary X K) (hk : 1 ≤ K) :
    imaginary (Border.enlarge 0 X) K := by
  obtain ⟨U,V,d,he,hu,hv,hd,hx⟩ := hi
  have hh : ‖(1:ℂ)‖ ≤ K := norm_one.le.trans hk
  refine ⟨Border.enlarge 1 U,Border.enlarge 1 V,Fin.cons 0 d,?_,
    enlarge_le hh hu,enlarge_le hh hv,?_,?_⟩
  · rw [enlarge_mul,he,mul_one,enlarge_one]
  · intro i
    cases i using Fin.cases <;> simp [hd]
  have ht : diagonal (Fin.cons 0 d) = Border.enlarge 0 (diagonal d) := by
    ext i j : 1
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Border.enlarge,diagonal_apply,Ne.symm (Fin.succ_ne_zero _)]
  rw [ht,enlarge_mul,enlarge_mul,hx,mul_one,one_mul]

def witness (A : Path n) (K ε d : ℝ) := Continuous A ∧
  (∀ x, realMat (A x) ∧ imaginary (A x) K) ∧
  ∀ j ∈ Ico 1 n, d ≤ growth A ε j 1 0

theorem witness.properties (hw : witness A K ε d) (hj : j ∈ Ico 1 n) (h : c*s ≤ d) :
    diagonalizable A 0 1 (K*K) ∧ (∀ x ∈ Icc (0:ℝ) 1, realMat (A x)) ∧
      sharp A ε c s j 1 0 := by
  refine ⟨fun x _ => ?_,fun x _ => (hw.2.1 x).1,?_⟩
  · obtain ⟨U,l,hu,hb,he,_⟩ := (hw.2.1 x).2.decompose
    exact ⟨U,l,hu,hb,he⟩
  have hs : S A j 1 0 = 0 := by
    unfold S
    simp_rw [fun x => (hw.2.1 x).2.zero hj.2.le]
    simp
  rw [sharp,hs,sub_zero]
  exact h.trans (hw.2.2 j hj)

theorem witness.extend (hw : witness A K ε d) (hk : 1 ≤ K) (he : 0 < ε) (hn : 2 ≤ n) :
    witness (place n ∘ A) K ε d := by
  refine ⟨(place n).continuous.comp hw.1,fun x => ⟨?_,(hw.2.1 x).2.enlarge hk⟩,?_⟩
  · change realMat (Border.enlarge 0 (A x))
    simpa only [Complex.ofReal_zero] using extend_real 0 (hw.2.1 x).1
  intro j hj
  have hj₁ := hj.1
  have hj₂ := hj.2
  have heq : place n ∘ A = Border.extend 0 A := by rw [Border.extend_eq];simp;rfl
  rw [heq]
  by_cases hl : j < n
  · exact (hw.2.2 j ⟨hj₁,hl⟩).trans (grow_low _ zero_le_one hw.1.continuousOn hl.le he)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hi : l ∈ Ico 1 n := ⟨by omega,by omega⟩
  apply (hw.2.2 l hi).trans
  simpa using grow_high 0 zero_le_one hw.1.continuousOn hi.2.le he

end Frozen
end Crossing
