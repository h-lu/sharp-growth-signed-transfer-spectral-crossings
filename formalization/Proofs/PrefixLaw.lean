module

public import Proofs.PrefixMaximum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

namespace Side
def prefixCost (n : ℕ) (B : ℝ) : ℝ := (n+1 : ℝ)*B
def vectorCost (n : ℕ) (B : ℝ) : ℝ := prefixCost n B + overhead n B

theorem valid.prefix_law (ho : out.valid ε τ B) (hb : 0 < B) (he : 0 < ε)
    (hz : invBound Z B) (hv : v ≠ 0) :
    finiteError (prefixMax out (lossList out.G Z ε v) out.G.last)
      (ε * log ‖act (out.scaleMat ε*Z) (unit v)‖) (prefixCost n B*ε) := by
  rw [prefix_eq out he]
  have hv' : unit v ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm hv];norm_num)
  have hn := Spectral.act_nonzero (det_prod ho.scale_det hz.1) hv'
  have hc : B ≤ prefixCost n B := by unfold prefixCost;nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply finite_maximum (finite_Iic _) nonempty_Iic he (norm_pos_iff.mpr hn) (hb.trans_le hc)
  · intro i hi
    have hi' : i < out.G.count := lt_of_le_of_lt hi ho.1.last_lt
    have hp := out.rate_pos ε i
    refine ⟨mul_nonneg hp.le Metric.infDist_nonneg,?_⟩
    apply (mul_le_mul_of_nonneg_left (kerRows.inf_upper hz (unit v) (out.G.headRows i)) hp.le).trans
    rw [mul_left_comm]
    exact mul_le_mul hc (ho.head_le he hi' Z (unit v)) (by positivity) (hb.le.trans hc)
  let f := fun j => out.rate ε j * kernelDistance out.G Z v j
  obtain ⟨i,hi,hm⟩ := (finite_Iic out.G.last).exists_maximalFor f _ nonempty_Iic
  have hm' (k) (hk : k ≤ out.G.last) : f k ≤ f i := le_of_not_gt fun h => h.not_ge (hm hk h.le)
  refine ⟨i,hi,?_⟩
  have h₀ : 0 ≤ B*f i := mul_nonneg hb.le (mul_nonneg (out.rate_pos _ _).le Metric.infDist_nonneg)
  rw [prefixCost,mul_assoc]
  suffices ‖act (out.scaleMat ε * Z) (unit v)‖ ≤ (Fintype.card (Fin n) + 1 : ℝ)*(B*f i) by
    simpa only [Fintype.card_fin] using this
  apply norm_vec_from_entries h₀
  intro k
  rw [coord]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm' (out.G.group k)
    (Nat.le_sub_one_of_lt (ho.1.group_lt k))) hb.le)
  rw [show B*f (out.G.group k) = out.rate ε (out.G.group k) *
    (B*kernelDistance out.G Z v (out.G.group k)) from mul_left_comm ..]
  refine mul_le_mul_of_nonneg_left ?_ (out.rate_pos _ _).le
  exact (PiLp.norm_apply_le (act (rows Z (out.G.headRows (out.G.group k))) (unit v))
    ⟨k,Groups.mem_head.mpr le_rfl⟩).trans (kerRows.inf_lower hz hb _ _)

theorem valid.incident_law (ho : out.valid ε τ B) (hi : inn.valid ε τ B)
    (hb : 0 < B) (he : 0 < ε) (ht : ε ≤ τ) (hz : invBound Z B) (hv : v ≠ 0) :
    finiteError (prefixMax out (lossList out.G Z ε (inn.incident ε v)) out.G.last)
      (ε * log ‖act (weighted out inn Z ε) v‖ - ε * log ‖inn.incident ε v‖)
      (vectorCost n B * τ) := by
  have hv' := hi.incoming_ne hv
  have hd := det_prod ho.scale_det hz.1
  apply (ho.prefix_law hb he hz hv').change (b := overhead n B*τ)
  · have hw : act (weighted out inn Z ε) v =
        act (out.T*out.H*(out.scaleMat ε*Z)) (inn.incident ε v) := by
      unfold weighted incident
      rw [← act_mul,ho.Vcomm]
      simp only [Matrix.mul_assoc]
    rw [hw,norm_act_unit,log_div (norm_ne_zero_iff.mpr (Spectral.act_nonzero hd hv'))
      (norm_ne_zero_iff.mpr hv'),← mul_sub,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos he]
    refine (mul_le_mul_of_nonneg_left (((ho.TH he ht hb).left _).log_action hd hv') he.le).trans_eq ?_
    rw [mul_div_cancel₀ _ he.ne']
  rw [vectorCost,add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht (by unfold prefixCost;positivity)) _

end Side
end Crossing

