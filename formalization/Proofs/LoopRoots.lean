module

public import Proofs.Monodromy
public import Proofs.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {r : ℕ} [NeZero r] {B : Mat r} {a : ℝ}

theorem top_root (B : Mat r) :
    (∃ z ∈ roots B, z.re = alpha B 0) ∧ (∀ z ∈ roots B, z.re ≤ alpha B 0) := by
  obtain ⟨v,hv,ho⟩ := ordered_labels B
  have he : alpha B 0 = (v 0).re := hv.alpha_eq ho 0
  refine ⟨⟨v 0,hv.mem _,he.symm⟩,?_⟩
  intro z hz
  rw [← hv, Multiset.mem_map] at hz
  obtain ⟨i,_,rfl⟩ := hz
  rw [he]
  exact ho (Fin.zero_le _)

theorem top_eq (h : ∃ z ∈ roots B, z.re = a) (hb : ∀ z ∈ roots B, z.re ≤ a) :
    alpha B 0 = a := by
  obtain ⟨x,hx,hxa⟩ := h
  obtain ⟨⟨y,hy,hyb⟩,hle⟩ := top_root B
  exact le_antisymm (hyb ▸ hb y hy) (hxa ▸ hle x hx)

theorem sigma_one (B : Mat r) : sigma 1 B = alpha B 0 := by
  rw [sigma_sum (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))]
  simp

theorem sigma_le_top {j : ℕ} (hj : j ≤ r) (B : Mat r) :
    sigma j B ≤ j * alpha B 0 := by
  obtain ⟨v,hv,ho⟩ := ordered_labels B
  rw [hv.sigma_eq ho hj]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (top_root B).2 _ (hv.mem (Fin.castLE hj i))

omit [NeZero r] in
theorem root_translate (B : Mat r) (a : ℝ) (z : ℂ) :
    z ∈ roots (a • (1 : Mat r) + B) ↔ z - a ∈ roots B := by
  rw [root_vec,root_vec]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_smul,
    eq_sub_iff_add_eq,add_comm]
  have he : (a:ℂ) • y = a • y := by ext i; simp
  rw [he]

theorem alpha_translate (B : Mat r) (a : ℝ) :
    alpha (a • (1 : Mat r) + B) 0 = a + alpha B 0 := by
  obtain ⟨⟨z,hz,he⟩,hb⟩ := top_root B
  refine top_eq ⟨z+a,(root_translate ..).mpr (by simpa),by simp [he,add_comm]⟩ ?_
  intro w hw
  have hh := hb _ ((root_translate ..).mp hw)
  simp only [Complex.sub_re,Complex.ofReal_re] at hh
  linarith

namespace Perron
open Examples Matrix

theorem loop_root_eq {z : ℂ} (hz : z ∈ roots (loop r a)) : z^r = a := by
  obtain ⟨y,hy,he⟩ := root_vec.mp hz
  have hh (i : Fin r) : (if i.val+1 = r then (a:ℂ) else 1) * y (shift i 1) = z * y i :=
    (loop_action _ _ _).symm.trans (congrFun he i)
  have hrec (k : ℕ) (hk : k < r) : y ⟨k,hk⟩ = z^k * y 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i : Fin r := ⟨k,by omega⟩
      have hs : shift i 1 = ⟨k+1,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      have ht := hh i
      rw [hs,ite_eq_right (show i.val+1 ≠ r by exact hk.ne),one_mul,ih i.isLt] at ht
      rw [pow_succ',mul_assoc]
      exact ht
  have h0 : y 0 ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa [h] using hrec i i.isLt
  let j : Fin r := ⟨r-1,by have := NeZero.ne r;omega⟩
  have hj : j.val+1 = r := by unfold j;simp; have := NeZero.ne r;omega
  have hs : shift j 1 = 0 := by ext; simp [shift,hj]
  have ht := hh j
  rw [ite_eq_left hj,hs,hrec j j.isLt,← mul_assoc,← pow_succ',hj] at ht
  exact mul_right_cancel₀ h0 ht.symm

theorem loop_root (z : ℂ) (he : z^r = a) : z ∈ roots (loop r a) := by
  refine root_vec.mpr ⟨fun i => z^i.val,?_,?_⟩
  · intro h
    have hx := congrFun h 0
    simp at hx
  funext i
  rw [loop_action,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i.val+1 = r
  · simp [shift,hi,← pow_succ',he]
  · simp [shift,hi,Nat.mod_eq_of_lt (show i.val+1 < r by omega),pow_succ']

theorem loop_alpha (ha : 0 ≤ a) : alpha (loop r (a^r)) 0 = a := by
  refine top_eq ⟨a,loop_root _ (by simp),rfl⟩ ?_
  intro z hz
  refine (Complex.re_le_norm z).trans ((pow_le_pow_iff_left₀ (norm_nonneg _) ha
    (NeZero.ne r)).mp ?_)
  rw [← norm_pow,loop_root_eq hz,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem loop_top {d : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    alpha (loop r (d^r * a)) 0 = d * a^(1/(r:ℝ)) := by
  have hh := loop_alpha (r := r) (show 0 ≤ d * a^(1/(r:ℝ)) by positivity)
  rwa [mul_pow,one_div,Real.rpow_inv_natCast_pow ha (NeZero.ne _), ← one_div] at hh

omit [NeZero r] in
theorem loop_trace (hr : 2 ≤ r) (a : ℝ) : (loop r a).trace = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [Matrix.diag_apply,loop,jordan,closing,show ¬ (i.val+1 = r ∧ i.val = 0) by omega]

end Perron
end Crossing
