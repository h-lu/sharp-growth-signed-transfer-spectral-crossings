module

public import Proofs.Composite

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Partition
open Cluster Adapt Variation Real
variable {n m i : ℕ} {s M L ρ d a b x y t ε δ C : ℝ} {A : Path n}
  {P : Mesh} {f c : Mat n → ℂ}
variable {T : Finset (Mat n → ℂ)} {H : ℝ}

def mass (T : Finset (Mat n → ℂ)) (H : ℝ) (m : ℕ) (A : Path n) (a b d x : ℝ) :=
  H + 2 * ∑ c ∈ T, termSpeed m A a b d c x

theorem mass_min (H : ℝ) (hd : 0 < d) (T : Finset (Mat n → ℂ)) (A : Path n)
    (m : ℕ) (a b x : ℝ) : H ≤ mass T H m A a b d x :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => speed_nonneg _ hd _ _ _))

theorem mass_part (hH : 1 ≤ H) (hd : 0 < d) (hc : c ∈ T) (A : Path n)
    (m : ℕ) (a b x : ℝ) : 2 * termSpeed m A a b d c x ≤ mass T H m A a b d x :=
  le_add_of_nonneg_of_le (zero_le_one.trans hH) (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun c => termSpeed m A a b d c x) (fun _ _ => speed_nonneg _ hd _ _ _) hc) (by norm_num))

theorem total_bound (hT : ∀ c ∈ T, ContDiff ℝ 2 c) (hH : 1 ≤ H)
    (hm : 1 < m) (hs : s ∈ Ioc 1 2) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ (A : Path n) (a b d : ℝ), regular s M a b A → a < b → b-a ≤ L →
      0 < d → IntervalIntegrable (mass T H m A a b d) volume a b ∧
        (∫ z in a..b, mass T H m A a b d z) ≤ C * factor m s d := by
  classical
  choose D hD hh using fun c : ↥T => speed_cost (hT c c.property) hm hs hM hL
  obtain ⟨J,hJ,hJ'⟩ := finite_upper Finset.univ D
  have h0 := zero_lt_one.trans_le hH
  have h1 := zero_lt_one.trans_le hJ
  refine ⟨H*L + 2*T.card*J + 1,by positivity,?_⟩
  intro A a b d h hab hl hd
  have hi : ∀ c ∈ T, IntervalIntegrable (termSpeed m A a b d c) volume a b :=
    fun c hc => speed_integrable m (hT c hc) h hs.1 hab hd
  have hi' : IntervalIntegrable (fun z => ∑ c ∈ T, termSpeed m A a b d c z) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum T hi
  refine ⟨intervalIntegrable_const.add (hi'.const_mul _),?_⟩
  simp only [mass]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi'.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hi]
  have hp := factor_pos m s hd
  have hx : (∑ c ∈ T, ∫ z in a..b, termSpeed m A a b d c z) ≤
      ∑ _ ∈ T, J*factor m s d := by
    apply Finset.sum_le_sum
    intro c hc
    exact (hh ⟨c,hc⟩ A a b d h hab hl hd).trans
      (mul_le_mul_of_nonneg_right (hJ' ⟨c,hc⟩ (Finset.mem_univ _)) hp.le)
  rw [Finset.sum_const,nsmul_eq_mul] at hx
  have hy := le_mul_of_one_le_right (mul_nonneg h0.le hL) (factor_one m s hd)
  linarith [mul_le_mul_of_nonneg_left hl h0.le]

theorem local_size (hr : 0 < ρ) (hH' : M ≤ ρ*H)
    (hd : 0 < d) (hs : 1 < s) (h : regular s M a b A)
    (hi : IntervalIntegrable (mass T H m A a b d) volume a b)
    (hp : P.onInterval a b) (hl : P.limits (mass T H m A a b d) (d^(m-1))) :
    Propagation.size P A (ρ*d^(m-1)) := by
  intro i hi' x hx
  have ht := hp.cut_mem hi'.le
  have hv := hp.cell_sub hi' hx
  have hu := intervalIntegral.integral_mono_on hx.1 intervalIntegrable_const
    (interval_sub hi ht hv) (fun z _ => mass_min H hd T A m a b z)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hu
  apply (lip h hs hv ht).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  apply (mul_le_mul_of_nonneg_right hH' (sub_nonneg.mpr hx.1)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans (hl i hi' x hx)) hr.le


theorem local_test (hT : ∀ c ∈ T, ContDiff ℝ 2 c) (hH : 1 ≤ H) (hm : 1 < m)
    (hab : a < b) (hd : 0 < d) (hs : 1 < s) (h : regular s M a b A)
    (hi : IntervalIntegrable (mass T H m A a b d) volume a b)
    (hp : P.onInterval a b) (hl : P.limits (mass T H m A a b d) (d^(m-1))) :
    ∀ i < P.cells, ∀ x ∈ Icc (P.cut i) (P.cut (i+1)), Small T m d (A (P.cut i)) (A x) := by
  intro i hi' x hx c hc K hK δ hδ hw
  have ht := hp.cut_mem hi'.le
  have hv := hp.cell_sub hi' hx
  have hu := intervalIntegral.integral_mono_on hx.1
    ((interval_sub (speed_integrable m (hT c hc) h hs hab hd) ht hv).const_mul 2)
    (interval_sub hi ht hv) (fun z _ => mass_part hH hd hc A m a b z)
  rw [intervalIntegral.integral_const_mul] at hu
  have hsub := Icc_subset_Icc ht.1 hv.2
  have hf := scalar_smooth (hT c hc)
  exact increment hm.le hK hd hδ hx.1
    ((hf.continuous.comp_continuousOn h.continuous).mono hsub)
    ((deriv_cont hf hab h hs).mono hsub)
    (fun _ hz => compose_deriv hf h hs ⟨ht.1.trans_lt hz.1,hz.2.trans_le hv.2⟩)
    ((le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (hu.trans (hl i hi' x hx))) hw

end Partition
end Crossing
