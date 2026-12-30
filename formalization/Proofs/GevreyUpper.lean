module

public import Proofs.GevreyCost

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

theorem gevrey_approximation (hτ : 1 ≤ τ) (hL₀ : 0 < L₀) (he : 0 < ε)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hs : 1 ≤ log (1/ε)) (hm : 2*M*ε ≤ 1)
    (hab : a ≤ b) (hl : b-a ≤ L) (ha : gevrey τ M L₀ a b A) :
    approximation A M a b ε (gevreyRate τ ε) (max (2*M) (budget τ L₀ L)) := by
  let y := log (1/ε)
  let k := ⌈y⌉₊
  have hk : y ≤ (k:ℝ) := Nat.le_ceil y
  have hy : 0 < y := zero_lt_one.trans_le hs
  have h₁ := hs.trans hk
  have h₂ := hy.trans_le hk
  have h₃ : (k:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hy.le).le.trans
    (by change 1 ≤ y at hs; linarith)
  have hb := ha.2 k
  let C := M * L₀^k * (k.factorial:ℝ)^τ
  have ho (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ Icc t b) (_ : x-t ≤ width τ L₀ k) :
      ‖iteratedDerivWithin k A (Icc a b) x - iteratedDerivWithin k A (Icc a b) t‖ ≤ 2*C := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb x ⟨ht.1.trans hx.1,hx.2⟩) (hb t ht))
  obtain ⟨P,Q,hp,hq,hc⟩ := approximate hab (width_pos hL₀ h₂ τ) (by unfold C; positivity)
    (by positivity) (ha.1 k) ho (gevrey_error hτ hL₀ he hM h₂ hk)
  have hd : ε ≤ gevreyRate τ ε := le_mul_of_one_le_right he.le
    (one_le_rpow hs (zero_le_one.trans hτ))
  have hδ := (he.trans_le hd).le
  refine ⟨(ha.1 0).continuousOn,fun x hx => by simpa using ha.2 0 x hx,
    P,_,Q,2*M*ε,hp,hq,hm,mul_le_mul (le_max_left _ _) hd he.le (by positivity),?_⟩
  have hh := hc.trans (gevrey_price hτ hL₀ hL hl hs h₁ h₃)
  apply (mul_le_mul_of_nonneg_left hh he.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

theorem gevrey_upper (hn : 0 < n) (hτ : 1 ≤ τ) (hL₀ : 0 < L₀) :
    upper n (fun M => gevrey τ M L₀) (gevreyRate τ) := by
  apply of_approximation hn
  intro M L hM hL
  have ht := eps_tends.const_mul (2*M)
  rw [mul_zero] at ht
  refine ⟨max (2*M) (budget τ L₀ L),by positivity,?_⟩
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    log_inv_tends.eventually (eventually_ge_atTop 1),ht.eventually_lt_const zero_lt_one]
    with ε he he' hs hm
  exact ⟨⟨he,he'⟩,le_mul_of_one_le_right he.le (one_le_rpow hs (zero_le_one.trans hτ)),
    fun a b A hab hl ha => gevrey_approximation hτ hL₀ he hM hL hs hm.le hab hl ha⟩

end Frozen
end Crossing
