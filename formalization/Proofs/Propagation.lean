module

public import Proofs.Chain
public import Proofs.Uniform

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Propagation
open Real
variable {n m j i : ℕ} {M L ρ s ε d R η K C e a b x t : ℝ}
  {A E T Y : Path n} {P : Mesh} {ζ : ℂ}

/-- Actual complex interpolation with an arbitrary integrable perturbation. -/
def drive (P : Mesh) (A E : Path n) (ζ : ℂ) :=
  interp A (background P A) ζ + E

def rate (A E : Path n) (m j : ℕ) (ε d η K x : ℝ) :=
  ε⁻¹ * (sigma j (A x) + K*η + K/d^(m-1) * ‖E x‖)

def estimate (P : Mesh) (A : Path n) (m : ℕ) (a b ε d C : ℝ) : Prop :=
  ∀ R ∈ Icc 2 (1/d), ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∀ E : Path n, IntervalIntegrable E volume a b →
  degrees n fun j => intervalPairs a b fun x t =>
    vol j (U (drive P A E ζ) ε x t) ≤
      C/d^(j*(m-1)) * exp ((S A j x t + C*R*d + C/d^(m-1)*(∫ u in t..x, ‖E u‖))/ε)

theorem drive_int (P : Mesh) (ζ : ℂ) (hA : IntervalIntegrable A volume a b)
    (hE : IntervalIntegrable E volume a b) : IntervalIntegrable (drive P A E ζ) volume a b :=
  (Interaction.interp_int hA (background_int P A a b) ζ).add hE

theorem sigma_int (hA : ContinuousOn A (Icc a b)) (hab : a ≤ b) (j : ℕ) :
    IntervalIntegrable (fun x => sigma j (A x)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (continuous_sigma n j).comp_continuousOn hA

theorem rate_int (hA : ContinuousOn A (Icc a b)) (hab : a ≤ b)
    (hE : IntervalIntegrable E volume a b) (m j : ℕ) (ε d η K : ℝ) :
    IntervalIntegrable (rate A E m j ε d η K) volume a b :=
  (((sigma_int hA hab j).add intervalIntegrable_const).add (hE.norm.const_mul _)).const_mul _

theorem integral_rate (hA : ContinuousOn A (Icc a b)) (hab : a ≤ b)
    (hE : IntervalIntegrable E volume a b) (m j : ℕ) (ε d η K : ℝ) :
    (∫ u in a..b, rate A E m j ε d η K u) =
      (S A j b a + K*η*(b-a) + K/d^(m-1)*(∫ u in a..b, ‖E u‖))/ε := by
  have hs := sigma_int hA hab j
  have h₀ : IntervalIntegrable (fun _ => K*η) volume a b := intervalIntegrable_const
  unfold rate
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hs.add h₀)
      (hE.norm.const_mul _),intervalIntegral.integral_add hs h₀,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      div_eq_inv_mul _ ε,mul_comm (b-a)]
  rfl

theorem estimate.mono (h : estimate P A m a b ε d K) (he : 0 < ε) (hd : 0 < d)
    (hk : 0 ≤ K) (hc : K ≤ C) : estimate P A m a b ε d C := by
  intro R hR ζ hz E hE j hj t ht x hx
  apply (h R hR ζ hz E hE j hj t ht x hx).trans
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) hR.1
  have hi := intervalIntegral.integral_nonneg (μ := volume) hx.1
    (f := fun u => ‖E u‖) (fun _ _ => norm_nonneg _)
  have hC := hk.trans hc
  gcongr

def expense (n : ℕ) (K L : ℝ) := max (K^(2*n)) (max (K*L+K) K)
theorem expense_ge (n : ℕ) (K L : ℝ) : K ≤ expense n K L :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem rate_total (_hp : P.onInterval a b) (hL : b-a ≤ L)
    (hA : ContinuousOn A (Icc a b)) (hE : IntervalIntegrable E volume a b)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b)
    (he : 0 < ε) (hd : 0 < d) (hR : 2 ≤ R) (hK : 1 ≤ K)
    (hcost : P.cells * e ≤ K*d/ε) :
    let C := expense n K L
    (∫ u in t..x, rate A E m j ε d (R*d) K u) + P.cells*e ≤
      (S A j x t + C*R*d + C/d^(m-1)*(∫ u in t..x, ‖E u‖))/ε := by
  have hk := zero_lt_one.trans_le hK
  have hr : 0 < R := by linarith
  have h₁ : K*(R*d)*(x-t) + K*d ≤ expense n K L *R*d := by
    calc
      _ ≤ K*(R*d)*L + K*R*d :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith [ht.1,hx.2]) (by positivity))
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hk.le (by linarith)) hd.le)
      _ = (K*L+K)*R*d := by ring
      _ ≤ _ := by
        gcongr
        exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ := intervalIntegral.integral_nonneg (μ := volume) hx.1
    (f := fun u => ‖E u‖) (fun _ _ => norm_nonneg _)
  rw [integral_rate (hA.mono (Icc_subset_Icc ht.1 hx.2)) hx.1 (interval_sub hE ht
    ⟨ht.1.trans hx.1,hx.2⟩)]
  apply (add_le_add_right hcost _).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ he.le
  have h₃ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (expense_ge n K L) (pow_nonneg hd.le (m-1))) h₂
  linarith


theorem assemble (hp : P.onInterval a b) (hL : b-a ≤ L) (hA : ContinuousOn A (Icc a b))
    (he : 0 < ε) (hd : 0 < d) (hK : 1 ≤ K) (he' : 0 ≤ e)
    (hcost : P.cells * e ≤ K*d/ε)
    (localBound : ∀ R ∈ Icc 2 (1/d), ∃ T : Path n,
      (∀ y ∈ Icc a b, (T y).det ≠ 0 ∧ ‖(T y)⁻¹‖ ≤ K ∧ ‖T y‖ ≤ K/d^(m-1)) ∧
      ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∀ E : Path n, IntervalIntegrable E volume a b →
      ∀ j ∈ Icc 1 n, ∀ Y : Path n, Evolves (drive P A E ζ) ε a b Y →
      ∀ i < P.cells, intervalPairs (P.cut i) (P.cut (i+1)) fun x t =>
        vol j (T x * Y x) ≤ exp ((∫ w in t..x, rate A E m j ε d (R*d) K w) + e) *
          vol j (T t * Y t)) :
    estimate P A m a b ε d (expense n K L) := by
  intro R hR ζ hz E hE j hj t ht x hx
  obtain ⟨T,hT,hs⟩ := localBound R hR
  have hi := drive_int P ζ ((intervalIntegrable_iff_integrableOn_Icc_of_le hp.le).mpr
    hA.integrableOn_Icc) hE
  have ht' := mem_uIcc_of_le ht.1 ht.2
  have hevol := evolves_U hp.le hi ht' ε
  have h := chain_volume (Y := fun u => U (drive P A E ζ) ε u t) (m := m) hp (rate_int hA hp.le hE m j ε d (R*d) K)
    hj.2 he' hK hd ht hx (Volterra.U_self hi ht' ε) hT (hs ζ hz E hE j hj (fun u => U (drive P A E ζ) ε u t) hevol)
  apply h.trans
  have hc := (zero_le_one.trans hK).trans (expense_ge n K L)
  exact mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    (exp_le_exp.mpr (rate_total hp hL hA hE ht hx he hd hR.1 hK hcost))
    (exp_pos _).le (by positivity)

theorem inside_cell (hp : P.onInterval a b) (hi : i < P.cells)
    (ht : t ∈ Icc (P.cut i) (P.cut (i+1))) (hx : x ∈ Icc t (P.cut (i+1))) :
    t ∈ Icc a b ∧ x ∈ Icc t b :=
  ⟨hp.cell_sub hi ht, ⟨hx.1,hx.2.trans (hp.cut_mem hi).2⟩⟩

theorem drive_on (hp : P.onInterval a b) (hi : i < P.cells)
    (A E : Path n) (ζ : ℂ) {u : ℝ} (hu : u ∈ Ico (P.cut i) (P.cut (i+1))) :
    drive P A E ζ u = A (P.cut i) + ζ • (A u - A (P.cut i)) + E u := by
  have he : background P A u = A (P.cut i) := Mesh.leftSample_on A hp hi hu
  simp only [drive,interp,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,he]

theorem drive_inner {X B' : Mat n} (he : 0 < ε) (hj : j ≤ n)
    (h : Dissipates j (X * B' * X⁻¹) (s + K*η))
    (hX : compoundCost n * (‖X‖ * ‖X⁻¹‖) ≤ K/d^(m-1))
    (N : Mat n) :
    Dissipates j (ε⁻¹ • (X * (B'+N) * X⁻¹))
      (ε⁻¹ * (s + K*η + K/d^(m-1)*‖N‖)) := by
  apply Dissipates.smul _ (by positivity)
  rw [mul_add,add_mul]
  apply (h.add (dissipates_norm _ hj)).mono
  apply add_le_add_right
  have hm := (norm_mul_le (X*N) X⁻¹).trans (mul_le_mul_of_nonneg_right
    (norm_mul_le X N) (norm_nonneg _))
  rw [mul_right_comm] at hm
  exact (mul_le_mul_of_nonneg_left hm (compoundCost_pos _).le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _))

end Propagation
end Crossing
