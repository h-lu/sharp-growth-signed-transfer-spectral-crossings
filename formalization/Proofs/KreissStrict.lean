module

public import Proofs.KreissGram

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

def scale (K : ℝ) := (4*K)^2+(1+4*K)^2

theorem scale_one (hk : 0 < K) : 1 ≤ scale K := by
  unfold scale
  nlinarith

theorem gram_upper [NeZero n] (hs : stable X K) (hk : 0 < K) (hz : ∀ z ∈ l, z.re < 0) :
    ‖gram X l‖ ≤ (scale K)^l.length := by
  induction l with
  | nil => simp [gram]
  | cons z l ih =>
    have hd := (hs.diff_bound hk (hz z (by simp))).2
    have hf : ‖factor X z‖ ≤ 1 + 4*K :=
      (norm_sub_le _ _).trans (add_le_add norm_one.le hd)
    have hl := ih (fun w hw => hz w (List.mem_cons_of_mem z hw))
    have hh := one_le_pow₀ (scale_one hk) (n := l.length)
    rw [gram,List.length_cons,pow_succ]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_mul_le _ _)
      (norm_mul_le _ _)) ?_)
    rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose]
    calc
      _ ≤ 4*K*(4*K) + (1+4*K)*(scale K^l.length*(1+4*K)) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul hl hf (norm_nonneg _) (zero_le_one.trans hh))
      _ ≤ scale K^l.length*(4*K*(4*K)) + (1+4*K)*(scale K^l.length*(1+4*K)) :=
        add_le_add_left (le_mul_of_one_le_left (by positivity) hh) _
      _ = _ := by nth_rw 4 [scale]; ring

theorem gram_decay (hs : stable X K) (hk : 0 < K) (hz : ∀ z ∈ l, z.re < 0)
    (ho : List.Pairwise (fun z w => w.re ≤ z.re) l)
    (ha : ∀ z ∈ l, z.re ≤ a) (hv : act (kill X l) v = 0) :
    inner ℝ v (act (gram X l) (act X v)) ≤ a * ‖v‖^2 := by
  induction l generalizing v a with
  | nil =>
    rw [kill_nil,act_one] at hv
    simp [hv]
  | cons z l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
    have hu := (hs.diff_bound hk (hz z (by simp))).1
    have ht := ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) h₂ h₁ (kill_tail hu hv)
    rw [gram_split,diff_energy hu,← act_mul (factor X z),(factor_comm hu).symm.eq,act_mul X]
    exact (add_le_add_right ht _).trans ((show z.re * (‖v‖^2 - ‖act (factor X z) v‖^2)
      + z.re * ‖act (factor X z) v‖^2 = z.re*‖v‖^2 by ring).trans_le
        (mul_le_mul_of_nonneg_right (ha z (by simp)) (sq_nonneg _)))

def cost (n : ℕ) (K : ℝ) := (2:ℝ)^n * (scale K)^n

theorem cost_one (n : ℕ) (hk : 0 < K) : 1 ≤ cost n K :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (scale_one hk))

theorem strict_metric [NeZero n] (hs : stable X K) (hk : 0 < K)
    (hn : ∀ z ∈ roots X, z.re < 0) :
    ∃ U : Mat n, ‖U‖ ≤ cost n K ∧ metricBounds U (cost n K) ∧ dissipative X U := by
  obtain ⟨l,hl,hm,ho,he⟩ := ordered_roots X
  have hz (z) (h : z ∈ l) := hn z (hm z h)
  have hv (v : Vec n) : act (kill X l) v = 0 := by rw [he,zero_act]
  let U := (2:ℝ)^n • gram X l
  have hu : U.IsHermitian := (gram_hermitian X l).smul (by exact star_trivial _)
  have hb : ‖U‖ ≤ cost n K := by
    unfold U cost
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left ((gram_upper hs hk hz).trans_eq (by rw [hl])) (by positivity)
  refine ⟨U,hb,⟨hu,fun v => ⟨?_,(form_le _ _).trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩⟩,?_⟩
  · have hh := gram_lower hs hk hz (hv v)
    rw [hl,form_eq] at hh
    rwa [form_eq,smul_act,real_inner_smul_right]
  intro v
  have hh := gram_decay hs hk hz ho (fun z h => (hz z h).le) (hv v)
  rw [zero_mul] at hh
  rw [energy_form hu,smul_act,real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)

end Kreiss
end Crossing
