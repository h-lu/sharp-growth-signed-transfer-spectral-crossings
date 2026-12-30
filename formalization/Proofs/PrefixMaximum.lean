module

public import Proofs.KernelDistance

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

theorem logWeight_exp (he : 0 < ε) (a u : ℝ) :
    (a : EReal) + logWeight ε u = logWeight ε (exp (a/ε)*u) := by
  have h := logWeight_offset he u (-a)
  rw [neg_div,neg_neg,EReal.coe_neg] at h
  change logWeight ε u + - -(a : EReal) = _ at h
  rwa [neg_neg,add_comm] at h

theorem finite_maximum {ι : Type} {S : Set ι} {f : ι → ℝ}
    (hs : S.Finite) (hn : S.Nonempty) (he : 0 < ε) (hy : 0 < y) (hc : 0 < C)
    (h₁ : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ C*y)
    (h₂ : ∃ i ∈ S, y ≤ C*f i) :
    finiteError (sSup {z : EReal | ∃ i ∈ S, z = logWeight ε (f i)}) (ε*log y) (C*ε) := by
  obtain ⟨i,hi,hm⟩ := hs.exists_maximalFor f S hn
  obtain ⟨j,hj,hj'⟩ := h₂
  have hm' (k) (hk : k ∈ S) : f k ≤ f i := le_of_not_gt fun h => h.not_ge (hm hk h.le)
  have h : y ≤ C * f i := hj'.trans (mul_le_mul_of_nonneg_left (hm' j hj) hc.le)
  have hp := pos_of_mul_pos_right (hy.trans_le h) hc.le
  refine ⟨ε*log (f i),?_,?_⟩
  · rw [show (↑(ε*log (f i)) : EReal) = logWeight ε (f i) by rw [logWeight,ite_eq_right hp.ne']]
    apply IsGreatest.csSup_eq
    refine ⟨⟨i,hi,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact logWeight_mono he (h₁ k hk).1 (hm' _ hk)
  rw [← mul_sub,abs_mul,abs_of_pos he,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ he.le
  apply log_exp_ratio hp hy
  · rw [mul_comm];exact (h₁ i hi).2.trans (mul_le_mul_of_nonneg_right (le_exp_above _) hy.le)
  rw [mul_comm];exact h.trans (mul_le_mul_of_nonneg_right (le_exp_above _) hp.le)

namespace Side

theorem rate_pos (out : Side n) (ε : ℝ) (i : ℕ) : 0 < out.rate ε i := exp_pos _

theorem valid.rate_anti (ho : out.valid ε τ B) (he : 0 < ε) :
    AntitoneOn (out.rate ε) (Iio out.G.count) :=
  fun _ hi _ hj h => exp_le_exp.mpr (div_le_div_of_nonneg_right (ho.2.1 hi hj h) he.le)

theorem coord (out : Side n) (Z : Mat n) (ε : ℝ) (v : Vec n) (j : Fin n) :
    ‖act (out.scaleMat ε * Z) v j‖ = out.rate ε (out.G.group j) * ‖act Z v j‖ := by
  rw [act_mul]
  change ‖(Matrix.diagonal _ *ᵥ (act Z v).ofLp) j‖ = _
  rw [mulVec_diagonal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (out.rate_pos _ _).le]

theorem valid.head_le (ho : out.valid ε τ B) (he : 0 < ε) (hi : i < out.G.count)
    (Z : Mat n) (v : Vec n) :
    out.rate ε i * ‖act (rows Z (out.G.headRows i)) v‖ ≤ ‖act (out.scaleMat ε*Z) v‖ := by
  refine le_trans ?_ (act_rows_le (out.scaleMat ε*Z) (out.G.headRows i) v)
  rw [← Real.norm_of_nonneg (out.rate_pos ε i).le,← norm_smul,EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq]
  apply sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro k _
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖out.rate ε i • act Z v k.val‖ ≤ ‖act (out.scaleMat ε * Z) v k.val‖
  rw [norm_smul,Real.norm_of_nonneg (out.rate_pos _ _).le,coord]
  exact mul_le_mul_of_nonneg_right (ho.rate_anti he (ho.1.group_lt _) hi
    (Groups.mem_head.mp k.property)) (norm_nonneg _)

theorem prefix_eq (out : Side n) (he : 0 < ε) (Z : Mat n) (v : Vec n) (m : ℕ) :
    prefixMax out (lossList out.G Z ε v) m = sSup {x : EReal | ∃ i ∈ Iic m,
      x = logWeight ε (out.rate ε i * kernelDistance out.G Z v i)} := by
  unfold prefixMax lossList
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_Iic,rate,← logWeight_exp he]
  change (∃ i ≤ m, x = (out.a i : EReal) + - - logWeight ε (kernelDistance out.G Z v i)) ↔ _
  simp only [neg_neg]

end Side
end Crossing

