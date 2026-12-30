module

public import Proofs.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Mesh
variable {a b x y δ : ℝ} {w : ℝ → ℝ} {P : Mesh}

theorem length_le (hi : IntervalIntegrable w volume a b)
    (hw : ∀ x ∈ Icc a b, 1 ≤ w x) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) :
    y-x ≤ ∫ u in x..y, w u := by
  have h := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
    (interval_sub hi hx hy) (fun t ht => hw t (Icc_subset_Icc hx.1 hy.2 ht))
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h

def limits (P : Mesh) (w : ℝ → ℝ) (δ : ℝ) :=
  ∀ i < P.cells, ∀ u ∈ Icc (P.cut i) (P.cut (i+1)), (∫ z in P.cut i..u, w z) ≤ δ

theorem limits.fine (h : limits P w δ) (hp : P.onInterval a b)
    (hi : IntervalIntegrable w volume a b) (hw : ∀ x ∈ Icc a b, 1 ≤ w x) : P.fine δ := by
  intro i hi'
  have hu := (hp.2.2 i hi').le
  exact (length_le hi hw (hp.cut_mem hi'.le) (hp.cut_mem hi') hu).trans
    (h i hi' _ (right_mem_Icc.mpr hu))

theorem by_integral (hab : a ≤ b) (hδ : 0 < δ)
    (hi : IntervalIntegrable w volume a b) (hw : ∀ x ∈ Icc a b, 1 ≤ w x) :
    ∃ P : Mesh, P.onInterval a b ∧ limits P w δ ∧
      (P.cells:ℝ) ≤ (∫ x in a..b, w x)/δ + 1 := by
  let V := fun x => ∫ z in a..x, w z
  have hv : ContinuousOn V (Icc a b) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (∫ z in x..y, w z) = V y - V x :=
    fun x hx y hy => eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (interval_sub hi ha hx) (interval_sub hi hx hy))
  have hm : StrictMonoOn V (Icc a b) := by
    intro x hx y hy hxy
    apply sub_pos.mp
    rw [← he x hx y hy]
    exact (sub_pos.mpr hxy).trans_le (length_le hi hw hx hy hxy.le)
  let Q := grid (V a) (V b) δ
  obtain ⟨hq,hf,hc⟩ := grid_spec (hm.monotoneOn ha hb hab) hδ
  let P : Mesh := ⟨Q.cells,fun i => Function.invFunOn V (Icc a b) (Q.cut i)⟩
  have hc' : ∀ i ≤ P.cells, P.cut i ∈ Icc a b ∧ V (P.cut i) = Q.cut i := by
    intro i hi
    exact Function.invFunOn_pos (intermediate_value_Icc hab hv (hq.cut_mem hi))
  have hp : P.onInterval a b := by
    refine ⟨hm.injOn (hc' _ (Nat.zero_le _)).1 ha ((hc' _ (Nat.zero_le _)).2.trans hq.1),
      hm.injOn (hc' _ le_rfl).1 hb ((hc' _ le_rfl).2.trans hq.2.1),?_⟩
    intro i hi
    apply (hm.lt_iff_lt (hc' i hi.le).1 (hc' (i+1) hi).1).mp
    rw [(hc' i hi.le).2,(hc' (i+1) hi).2]
    exact hq.2.2 _ hi
  refine ⟨P,hp,?_,?_⟩
  · intro i hi u hu
    rw [he _ (hp.cut_mem hi.le) u (hp.cell_sub hi hu)]
    apply (sub_le_sub (hm.monotoneOn (hp.cell_sub hi hu) (hp.cut_mem hi) hu.2)
      (le_refl (V (P.cut i)))).trans
    rw [(hc' i hi.le).2,(hc' (i+1) hi).2]
    exact hf _ hi
  · have h : (Q.cells:ℝ) ≤ (V b-V a)/δ+1 := hc
    simpa only [P,V,intervalIntegral.integral_same,sub_zero] using h

end Mesh
end Crossing
