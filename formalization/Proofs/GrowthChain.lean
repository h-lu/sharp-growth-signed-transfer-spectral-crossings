module

public import Proofs.Cap

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Exceptional
open Adapt Cluster Crossing.Partition Propagation Moving Real
variable {n m j i : ℕ} {s M L ρ ε d a b x y t u v δ C H K : ℝ}
  {A : Path n} {P : Mesh} {T : Finset (Mat n → ℂ)}

theorem growth_chain (hp : P.onInterval a b) (hA : ContinuousOn A (Icc a b))
    (he : 0 < ε) (hj : j ∈ Icc 1 n) (e : ℕ → ℝ) (hpos : ∀ i < P.cells, 0 ≤ e i)
    (step : ∀ i < P.cells, intervalPairs (P.cut i) (P.cut (i+1)) fun x t =>
      growth A ε j x t ≤ S A j x t + e i) :
    intervalPairs a b fun x t =>
      growth A ε j x t ≤ S A j x t + ∑ i ∈ Finset.range P.cells, e i := by
  intro t ht x hx
  have hi := int_of_Icc hp.le hA.integrableOn_Icc
  let g := fun z => ε⁻¹ * sigma j (A z)
  have hg := (sigma_int hA hp.le j).const_mul ε⁻¹
  have hv : ∀ u v, (∫ z in u..v, g z) = S A j v u / ε := by
    intro u v
    rw [div_eq_inv_mul,S]
    exact intervalIntegral.integral_const_mul _ _
  have hs : ∀ i < P.cells, intervalPairs (P.cut i) (P.cut (i+1)) fun v u =>
      vol j (U A ε v t) ≤ exp ((∫ z in u..v, g z) + e i / ε) * vol j (U A ε u t) := by
    intro i hi' u hu v hvl
    obtain ⟨hu',hv'⟩ := inside_cell hp hi' hu hvl
    have hvol := vol_positive hp.le hi hj.2 hu' hv' ε
    have hstep : growth A ε j v u ≤ S A j v u + e i := step i hi' u hu v hvl
    rw [growth,← le_div_iff₀' he,add_div] at hstep
    rw [hv,← U_compose hp.le hi (mem_uIcc_of_le ht.1 ht.2)
      (mem_uIcc_of_le hu'.1 hu'.2) (mem_uIcc_of_le (hu'.1.trans hv'.1) hv'.2)]
    exact (vol_mul_le _ _ _).trans (mul_le_mul_of_nonneg_right
      ((exp_log hvol).symm.trans_le (exp_le_exp.mpr hstep)) (norm_nonneg _))
  have ht' := mem_uIcc_of_le ht.1 ht.2
  have h := hp.chain (v := fun z => vol j (U A ε z t)) (g := g) hg (fun _ _ => norm_nonneg _)
    (cost := fun i => e i/ε) (fun i hi => div_nonneg (hpos i hi) he.le) hs ht hx
  rw [Volterra.U_self hi ht' ε,vol_unit hj.2,mul_one,hv,← Finset.sum_div,← add_div] at h
  have h' := log_le_log (vol_positive hp.le hi hj.2 ht hx ε) h
  rw [log_exp,le_div_iff₀' he] at h'
  exact h'

variable {w : ℝ → ℝ}
def allowance (P : Mesh) (w : ℝ → ℝ) (C d δ : ℝ) (i : ℕ) :=
  C*d*(∫ z in P.cut i..P.cut (i+1), w z) + δ*d

theorem allowance_le (hp : P.onInterval a b)
    (hw : ∀ z ∈ Icc a b, 0 ≤ w z) (hc : 0 < C) (hd : 0 < d) (hi' : i < P.cells) :
    δ*d ≤ allowance P w C d δ i :=
  le_add_of_nonneg_left (mul_nonneg (mul_pos hc hd).le
    (intervalIntegral.integral_nonneg (hp.2.2 i hi').le (fun _ hz => hw _ (hp.cell_sub hi' hz))))

theorem allowance_total (hp : P.onInterval a b) (hi : IntervalIntegrable w volume a b)
    (hc : 0 < C) (hd : 0 < d) (hδ : 0 < δ) (hmass : (∫ z in a..b, w z) ≤ δ/(2*C)) :
    (∑ i ∈ Finset.range P.cells, allowance P w C d (δ/(2*(P.cells+1:ℝ))) i) ≤ δ*d := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := P.cut) (n := P.cells)
    (fun _ hi' => interval_sub hi (hp.cut_mem hi'.le) (hp.cut_mem hi'))
  rw [hp.1,hp.2.1] at hsum
  simp only [allowance,Finset.sum_add_distrib,← Finset.mul_sum,hsum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hmass (mul_pos hc hd).le
  have h2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (a := (P.cells:ℝ)) zero_le_one) (by positivity : 0 ≤ δ/(2*(P.cells+1:ℝ))*d)
  rw [mul_left_comm (δ / _)]
  apply (add_le_add h1 h2).trans_eq
  field_simp
  ring

end Exceptional
end Crossing
