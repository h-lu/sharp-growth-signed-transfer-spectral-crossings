module

public import Proofs.Reached
public import Proofs.Contact
public import Proofs.MinorLaw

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

theorem finiteError.mono {w : EReal} (h : finiteError w x a) (hab : a ≤ b) : finiteError w x b :=
  let ⟨y,hy,he⟩ := h
  ⟨y,hy,he.trans hab⟩

theorem minor_upper (ho : out.valid ε τ B) (hi : inn.valid ε τ B) (he : 0 < ε)
    (hb : 0 < B) (hz : ‖Z‖ ≤ B) (hj : j ≤ n) :
    minorMax out inn Z ε j ≤ ((out.leading j + inn.leading j + n*B*ε : ℝ) : EReal) := by
  apply sSup_le
  rintro _ ⟨I,J,rfl⟩
  by_cases h : ‖wedge j Z I J‖ = 0
  · simp [logWeight,h]
  have hp := (norm_nonneg _).lt_of_ne (Ne.symm h)
  rw [logWeight,ite_eq_right h,← EReal.coe_add,EReal.coe_le_coe_iff]
  apply add_le_add (add_le_add (ho.weight_le hj I) (hi.weight_le hj J))
  have h₀ : ‖wedge j Z I J‖ ≤ B^j := (entry_le _ _ _).trans
    ((vol_le_pow _ hj).trans (pow_le_pow_left₀ (norm_nonneg _) hz _))
  rw [mul_comm ε]
  apply mul_le_mul_of_nonneg_right _ he.le
  refine (log_le_log hp h₀).trans ?_
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left (log_le_self hb.le) (Nat.cast_nonneg j) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb.le)

theorem minor_lower (he : 0 < ε) {d : ℝ} (hd : 0 < d) (I J : Index n j)
    (h₁ : out.weight I = out.leading j) (h₂ : inn.weight J = inn.leading j)
    (hz : d ≤ ‖wedge j Z I J‖) :
    ((out.leading j + inn.leading j - |log d| * ε : ℝ) : EReal) ≤ minorMax out inn Z ε j := by
  refine le_trans ?_ (le_sSup (s := {z : EReal | ∃ I J : Index n j, z =
    ((out.weight I + inn.weight J : ℝ) : EReal) + logWeight ε ‖wedge j Z I J‖}) ⟨I,J,rfl⟩)
  rw [logWeight,ite_eq_right (hd.trans_le hz).ne',h₁,h₂,← EReal.coe_add,EReal.coe_le_coe_iff,
    sub_eq_add_neg,← neg_mul,mul_comm ε]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ((neg_abs_le _).trans
    (log_le_log hd hz)) he.le) _

theorem rectangle_law (n : ℕ) (hb : 0 < B) (hd : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (out inn : Side n) (Z : Mat n) (ε τ : ℝ),
      0 < ε → out.valid ε τ B → inn.valid ε τ B → invBound Z B →
      allRectangles out inn Z δ → degrees n fun j =>
        finiteError (minorMax out inn Z ε j) (out.leading j + inn.leading j) (C*ε) := by
  obtain ⟨d,hp,hd'⟩ := Pivot.uniform n B hd
  refine ⟨1 + n*B + |log d|,by positivity,?_⟩
  intro out inn Z ε τ he ho hi hz hr j hj
  obtain ⟨ho',hu⟩ := ho.1.reached hj.2
  obtain ⟨hi',hw⟩ := hi.1.reached hj.2
  obtain ⟨⟨I,J⟩,⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := hd' j hj.2 _ _ _ _
    ⟨out.G.before_subset _,inn.G.before_subset _,ho.1.before_card_le hj.2,
      hi.1.before_card_le hj.2,hu,hw⟩ Z hz.2.1 (hr.extended ho' hi')
  have hz₁ := minor_lower he hp I J (Side.weight_eq ho.1 hj.2 I h₁ h₂)
    (Side.weight_eq hi.1 hj.2 J h₃ h₄) h₅
  have hz₂ := minor_upper ho hi he hb hz.2.1 hj.2
  apply finiteError_of_bounds
  · exact le_trans (EReal.coe_le_coe_iff.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le) _)) hz₁
  exact hz₂.trans (EReal.coe_le_coe_iff.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (log d)]) he.le) _))

end Crossing

