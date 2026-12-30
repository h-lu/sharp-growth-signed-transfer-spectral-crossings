module

public import Proofs.Duhamel

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

theorem rect_norm {I J : Rows n} [Nonempty I] [Nonempty J] (X : Mat n) : ‖rect X I J‖ ≤ ‖X‖ := by
  let s : I → Fin n := Subtype.val
  let t : J → Fin n := Subtype.val
  have hs : Function.Injective s := Subtype.val_injective
  have ht : Function.Injective t := Subtype.val_injective
  have he : rect X I J = selectMat s * X * (selectMat t)ᴴ := by
    rw [select_mul,selectMat,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
      Matrix.mul_submatrix_one];rfl
  rw [he]
  apply le_trans (Matrix.l2_opNorm_mul _ _)
  rw [Matrix.l2_opNorm_conjTranspose,select_norm ht,mul_one]
  simpa [select_norm hs] using Matrix.l2_opNorm_mul (selectMat s) X

theorem block_entry_bound {X Y Z : Mat n} (hG : G.valid) (hx : G.diag X = X)
    (hz : G.diag Z = Z) (u v : Fin n) :
    ‖(X*Y*Z) u v‖ ≤ ‖block G X (G.group u)‖ * ‖block G Z (G.group v)‖ * ‖Y‖ := by
  let i := G.group u
  let j := G.group v
  let _ : Nonempty (G.part i) := hG.nonempty (hG.group_lt u)
  let _ : Nonempty (G.part j) := hG.nonempty (hG.group_lt v)
  have hh := entry_le (rect (X*Y*Z) (G.part i) (G.part j))
    ⟨u,Groups.mem_part.mpr rfl⟩ ⟨v,Groups.mem_part.mpr rfl⟩
  refine hh.trans ?_
  rw [(G.part_stable j).right hz,(G.part_stable i).left hx,mul_right_comm]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (rect_norm Y) (norm_nonneg _)))
    (norm_nonneg _))

namespace Green
open Real BlockFlows
variable {B Y Z : Path n} {u v : Fin n} {R : ℝ}

theorem transport_bound (hG : G.valid) (ha : ContinuousOn A (Icc c b))
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) (B : Path n) (ε : ℝ) (u v : Fin n) :
    ‖transported A B ε x t u v‖ ≤ ratioNorm G A ε (G.group u) (G.group v) x t * ‖B t‖ :=
  block_entry_bound hG (Groups.diag_U ha hd ht hx ε) (Groups.diag_U ha hd hx ht ε) u v

theorem decay_int (hm : 0 < μ) (he : 0 < ε) (a : ℝ) :
    (∫ y in (0:ℝ)..a, exp (-μ*y/ε)) ≤ ε/μ := by
  let f := fun y => exp (-μ*y/ε)*(-ε/μ)
  have hd (y : ℝ) : HasDerivAt f (exp (-μ*y/ε)) y := by
    convert ((((hasDerivAt_id' y).const_mul (-μ)).div_const ε).exp.mul_const (-ε/μ)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (by apply Continuous.intervalIntegrable;fun_prop)]
  unfold f
  rw [mul_zero,zero_div,exp_zero,one_mul,neg_div,mul_neg,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem response_entry (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b))
    (ht : t ∈ Icc c b) (hx : x ∈ Icc c b) (ε : ℝ) (u v : Fin n) :
    response A B ε t x u v = ∫ y in t..x, transported A B ε x y u v :=
  ((Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.intervalIntegral_comp_comm
    (int_sub (cont ha hb hx ε) ht hx)).symm

theorem response_lower (hG : G.valid) (ha : ContinuousOn A (Icc c b))
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (hb : ContinuousOn B (Icc c b)) (hB : ∀ y ∈ Icc c b, ‖B y‖ ≤ R)
    (hC : 0 < C) (hm : 0 < μ) (he : 0 < ε)
    (h : decay G A c b ε C μ) (hx : x ∈ Icc c b) (hu : G.group v < G.group u) :
    ‖response A B ε c x u v‖ ≤ (C*R)*(ε/μ) := by
  have hr := (norm_nonneg _).trans (hB x hx)
  rw [response_entry ha hb (left_mem_Icc.mpr (hx.1.trans hx.2)) hx]
  let f := fun y => (C*R)*exp (-μ*(x-y)/ε)
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := f) hx.1 ?_
    (by unfold f;apply Continuous.intervalIntegrable;fun_prop)).trans ?_
  swap
  · unfold f
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
      (fun y => exp (-μ*y/ε)) x,sub_self]
    exact mul_le_mul_of_nonneg_left (decay_int hm he _) (by positivity)
  filter_upwards with y hy
  have hy' : y ∈ Icc c b := ⟨hy.1.le,hy.2.trans hx.2⟩
  have hz := h y hy' x ⟨hy.2,hx.2⟩ _ (hG.group_lt u) _ hu
  unfold f
  rw [mul_right_comm]
  exact (transport_bound hG ha hd hy' hx B ε u v).trans
    (mul_le_mul hz (hB y hy') (norm_nonneg _) (by positivity))

theorem response_upper (hG : G.valid) (ha : ContinuousOn A (Icc c b))
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (hb : ContinuousOn B (Icc c b)) (hB : ∀ y ∈ Icc c b, ‖B y‖ ≤ R)
    (hC : 0 < C) (hm : 0 < μ) (he : 0 < ε)
    (h : decay G A c b ε C μ) (hx : x ∈ Icc c b) (hu : G.group u < G.group v) :
    ‖response A B ε b x u v‖ ≤ (C*R)*(ε/μ) := by
  have hr := (norm_nonneg _).trans (hB x hx)
  rw [response_entry ha hb (right_mem_Icc.mpr (hx.1.trans hx.2)) hx,
    intervalIntegral.integral_symm,norm_neg]
  let f := fun y => (C*R)*exp (-μ*(y-x)/ε)
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := f) hx.2 ?_
    (by unfold f;apply Continuous.intervalIntegrable;fun_prop)).trans ?_
  swap
  · unfold f
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
      (fun y => exp (-μ*y/ε)) x,sub_self]
    exact mul_le_mul_of_nonneg_left (decay_int hm he _) (by positivity)
  filter_upwards with y hy
  have hy' : y ∈ Icc c b := ⟨hx.1.trans hy.1.le,hy.2⟩
  have hz := h x hx y ⟨hy.1.le,hy.2⟩ _ (hG.group_lt v) _ hu
  dsimp only [ratioNorm] at hz
  rw [mul_comm] at hz
  unfold f
  rw [mul_right_comm]
  exact (transport_bound hG ha hd hy' hx B ε u v).trans
    (mul_le_mul hz (hB y hy') (norm_nonneg _) (by positivity))

end Green
end Crossing
