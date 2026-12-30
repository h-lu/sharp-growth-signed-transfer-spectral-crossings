module

public import Proofs.KreissRoots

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

theorem form_eq (U : Mat n) (v : Vec n) : form U v = inner ℝ v (act U v) :=
  (real_inner_coord v _).symm

theorem adjoint_inner (U : Mat n) (u v : Vec n) :
    inner ℝ u (act Uᴴ v) = inner ℝ (act U u) v := by
  rw [inner_re,inner_re]
  change (inner ℂ u (Matrix.toEuclideanLin Uᴴ v)).re = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
  rfl

theorem form_gram (U : Mat n) (v : Vec n) : form (Uᴴ * U) v = ‖act U v‖^2 := by
  rw [form_eq,act_mul,adjoint_inner,real_inner_self_eq_norm_sq]

theorem energy_form (h : U.IsHermitian) (X : Mat n) (v : Vec n) :
    form (Xᴴ * U + U * X) v = 2 * inner ℝ v (act U (act X v)) := by
  have he : inner ℝ (act X v) (act U v) = inner ℝ v (act U (act X v)) := by
    rw [real_inner_comm,← adjoint_inner,h.eq]
  rw [form_eq,act_add,act_mul,inner_add_right,adjoint_inner,he,act_mul,two_mul]

theorem form_le (U : Mat n) (v : Vec n) : form U v ≤ ‖U‖*‖v‖^2 := by
  rw [form_eq]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left (norm_act_le U v) (norm_nonneg _)).trans_eq (by ring))

def gram (X : Mat n) : List ℂ → Mat n
  | [] => 0
  | z::l => (diff X z)ᴴ * diff X z + (factor X z)ᴴ * (gram X l * factor X z)

theorem gram_hermitian (X : Mat n) (l : List ℂ) : (gram X l).IsHermitian := by
  induction l with
  | nil => simp [gram,IsHermitian]
  | cons z l ih =>
    rw [gram]
    apply (isHermitian_conjTranspose_mul_self _).add
    unfold IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ih.eq,mul_assoc]

theorem gram_split (X : Mat n) (z : ℂ) (l : List ℂ) (u v : Vec n) :
    inner ℝ u (act (gram X (z::l)) v) =
      inner ℝ (act (diff X z) u) (act (diff X z) v) +
      inner ℝ (act (factor X z) u) (act (gram X l) (act (factor X z) v)) := by
  rw [gram,act_add,inner_add_right,act_mul,adjoint_inner,act_mul,adjoint_inner,act_mul]

theorem gram_lower (hs : stable X K) (hk : 0 < K) (hz : ∀ z ∈ l, z.re < 0)
    (hv : act (kill X l) v = 0) : ‖v‖^2 ≤ (2:ℝ)^l.length * form (gram X l) v := by
  induction l generalizing v with
  | nil =>
    rw [kill_nil,act_one] at hv
    simp [hv,form_eq]
  | cons z l ih =>
    have hu := (hs.diff_bound hk (hz z (by simp))).1
    have h₁ := ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) (kill_tail hu hv)
    have h₂ : ‖v‖^2 ≤ 2 * (‖act (diff X z) v‖^2 + ‖act (factor X z) v‖^2) := by
      have he : v = act (diff X z) v + act (factor X z) v := by
        rw [factor,act_sub,act_one,add_sub_cancel]
      have hh := (congrArg norm he).le.trans (norm_add_le _ _)
      nlinarith [sq_nonneg (‖act (diff X z) v‖ - ‖act (factor X z) v‖),norm_nonneg v]
    have h₃ := le_mul_of_one_le_left (sq_nonneg ‖act (diff X z) v‖)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := l.length))
    rw [List.length_cons,pow_succ (2:ℝ) l.length,form_eq,gram_split,real_inner_self_eq_norm_sq]
    rw [form_eq] at h₁
    linarith

end Kreiss
end Crossing
