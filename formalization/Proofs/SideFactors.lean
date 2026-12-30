module

public import Proofs.ReversedSides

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

theorem Side.of_global {D : Side n} (hg : D.G.valid) (ha : AntitoneOn D.a (Iio D.G.count))
    (ht : invBound D.T B) (hd : D.G.diag D.H = D.H) (hh : invBound D.H (exp (τ/ε))) :
    D.valid ε τ B := by
  refine ⟨hg,ha,ht,hd,?_⟩
  intro i hi
  have := hg.nonempty hi
  exact ⟨Groups.block_det hd hh.1 _,(rect_le _).trans hh.2.1,
    by rw [Groups.block_inv hd hh.1];exact (rect_le _).trans hh.2.2⟩

theorem invBound.reverse [NeZero n] (h : invBound X B) :
    invBound (reverseMat n * X * reverseMat n) B := by
  simpa using ((reverse_bound n).mul h).mul (reverse_bound n)

namespace Passage
theorem tau_eq (P : Passage n k) (l : ℝ) :
    P.τ (1/l) = (open Classical in if P.skew then 1/l else log l / l) := by
  unfold τ
  simp [div_eq_mul_inv,mul_comm]

theorem tau_bounds (P : Passage n k) (hl : 0 < l) (hh : 1 ≤ log l) :
    1/l ≤ P.τ (1/l) ∧ P.τ (1/l) ≤ log l/l := by
  rw [tau_eq]
  split <;> exact ⟨by first | exact le_rfl | exact div_le_div_of_nonneg_right hh hl.le,
    by first | exact le_rfl | exact div_le_div_of_nonneg_right hh hl.le⟩

theorem log_decay : Tendsto (fun l : ℝ => log l / l) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem tau_small {η : ℝ} (n k : ℕ) (K : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Passage n k, K * P.τ (1/l) ≤ η := by
  have ht := (log_decay.const_mul |K|)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ht.eventually_le_const hη] with l hl hh h P
  obtain ⟨ha,hb⟩ := P.tau_bounds hl hh
  exact (mul_le_mul (le_abs_self _) hb ((by positivity : 0 ≤ 1/l).trans ha) (abs_nonneg _)).trans h

theorem rotation_bounds (n k : ℕ) (M g b : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g →
      ∀ a : ℝ, |a| ≤ b^2+1 →
        invBound (P.rotation (l*a)) (exp (K * P.τ (1/l) / (1/l))) := by
  by_cases hn : n = 0
  · exact ⟨1,le_rfl,Eventually.of_forall fun _ _ hp => False.elim (hp.groups.dim_pos.ne' hn)⟩
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨K,hK,he⟩ := neutral_estimate n ((b^2+1)*(2*M))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with l hl hh P hp
  have hpos : 0 < l := by linarith
  have hm := hp.posM
  have hnorm (a : ℝ) (ha : |a| ≤ b^2+1) :
      ‖P.rotation (l*a)‖ ≤ exp (K * P.τ (1/l) / (1/l)) := by
    rw [tau_eq]
    split
    · next h =>
      rw [CStarRing.norm_coe_unitary (⟨_,h.unitary (l*a)⟩ : unitary (Mat n)),
        mul_div_cancel_right₀ _ (by positivity : 1/l ≠ 0)]
      exact one_le_exp (zero_le_one.trans hK)
    rw [show K * (log l / l) / (1/l) = K * log l by field_simp,
      rotation,← smul_smul]
    apply he l hl hh (a • P.Ω) _ (hp.scaled_neutral a)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha hp.boundΩ (norm_nonneg _) (by positivity)
  exact fun a ha => ⟨P.rotation_det _,hnorm _ ha,by
    rw [rotation_inv,← mul_neg];exact hnorm _ (by rwa [abs_neg])⟩

namespace bounded
variable (h : P.bounded M g)
include h

theorem side_valid (hB : 1 ≤ B) (hb : 1 < b) (hx : x ∈ Icc 0 b)
    (hr : ∀ a : ℝ, |a| ≤ b^2+1 → invBound (P.rotation (l*a)) (exp (τ/(1/l)))) :
    (P.outgoing l x).valid (1/l) τ B ∧ (P.inward l).valid (1/l) τ B := by
  let _ := h.ne
  constructor
  · apply Side.of_global h.groups _ _ (h.diagRot _)
    · rw [outgoing]
      simp only
      rw [mul_div_assoc]
      apply hr
      rw [abs_of_nonneg (by positivity : 0 ≤ x^2/2)]
      nlinarith [hx.1,hx.2]
    · intro i _ j hj hij
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h.anti hj hij)
        (sq_nonneg x)) (by norm_num)
    exact ⟨by simp [outgoing],by simpa [outgoing],by simpa [outgoing]⟩
  apply Side.of_global h.groups.flip _ ((reverse_bound n).mono hB) (Groups.flip_diag (h.diagRot _))
  · change invBound (reverseMat n * P.rotation (-l/2) * reverseMat n) _
    rw [show -l/2 = l*(-1/2) by ring]
    exact (hr _ (by rw [abs_of_neg (by norm_num : (-1:ℝ)/2 < 0)];nlinarith)).reverse
  intro i _ j _ hij
  exact div_le_div_of_nonneg_right (neg_le_neg (h.anti
    ((Nat.sub_le ..).trans_lt h.groups.last_lt) (Nat.sub_le_sub_left hij _))) (by norm_num)

theorem entry_gap (l : ℝ) : (P.inward l).gapAtEntry (g/2) := by
  intro i hi
  change -P.γ (P.G.last-i)/2 + g/2 ≤ -P.γ (P.G.last-0)/2
  have ht : P.G.last-i < P.G.last := Nat.sub_lt (by
    have := h.1.2.1
    unfold Groups.last;omega) hi.1
  rw [Nat.sub_zero]
  linarith [h.separated h.groups.last_lt ht]

end bounded
end Passage
end Crossing
