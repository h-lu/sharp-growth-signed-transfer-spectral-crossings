module

public import Proofs.Expansion

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Mesh

variable {P : Mesh} {a b : ℝ} {i : ℕ} {u : ℝ}

def width (P : Mesh) (i : ℕ) := P.cut (i+1) - P.cut i

def leftSample {E : Type*} [AddCommMonoid E] (P : Mesh) (f : ℝ → E) (u : ℝ) :=
  ∑ i ∈ Finset.range P.cells, if u ∈ Ico (P.cut i) (P.cut (i+1)) then f (P.cut i) else 0

theorem leftSample_on {E : Type*} [AddCommMonoid E] (f : ℝ → E)
    (hp : P.onInterval a b) (hi : i < P.cells) (hu : u ∈ Ico (P.cut i) (P.cut (i+1))) :
    P.leftSample f u = f (P.cut i) := by
  have hm := hp.cut_mono
  unfold leftSample
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), ite_eq_left hu]
  intro j hj hji
  have hj' := Finset.mem_range.mp hj
  apply ite_eq_right
  intro hv
  rcases hji.lt_or_gt with h|h
  · exact hv.2.not_ge ((hm ⟨Nat.zero_le _,h.trans_le hi.le⟩
      ⟨Nat.zero_le _,hi.le⟩ h).trans hu.1)
  · exact hu.2.not_ge ((hm ⟨Nat.zero_le _,h.trans_le hj'.le⟩
      ⟨Nat.zero_le _,hj'.le⟩ h).trans hv.1)

theorem leftSample_int {E : Type*} [NormedAddCommGroup E] (P : Mesh) (f : ℝ → E)
    (x y : ℝ) : IntervalIntegrable (P.leftSample f) volume x y := by
  let g := fun i => (Ico (P.cut i) (P.cut (i+1))).indicator (fun _ => f (P.cut i))
  have he : P.leftSample f = ∑ i ∈ Finset.range P.cells, g i := by
    funext v
    rw [Finset.sum_apply, leftSample]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v ∈ Ico (P.cut i) (P.cut (i+1)) <;> simp [g,h]
  rw [he]
  apply IntervalIntegrable.sum
  intro i _
  exact intervalIntegrable_iff.mpr
    ((intervalIntegrable_const (c := f (P.cut i))).def'.indicator measurableSet_Ico)

def lag (P : Mesh) (u : ℝ) : ℝ := u - P.leftSample id u
def mass (P : Mesh) := ∫ u in (0 : ℝ)..1, P.lag u

theorem lag_int (P : Mesh) (x y : ℝ) : IntervalIntegrable P.lag volume x y :=
  (continuous_id.intervalIntegrable x y).sub (P.leftSample_int id _ _)

theorem lag_cell (hp : P.onInterval a b) (hi : i < P.cells) :
    (∫ u in P.cut i..P.cut (i+1), P.lag u) = P.width i ^ 2 / 2 := by
  have h := hp.2.2 i hi
  calc
    _ = ∫ u in P.cut i..P.cut (i+1), u - P.cut i := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le h.le]
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := P.cut i) (b := P.cut (i+1))] with x hx hx'
      have hmem : x ∈ Ioo (P.cut i) (P.cut (i+1)) := hx.mpr hx'
      exact congrArg (x - ·) (leftSample_on id hp hi ⟨hmem.1.le,hmem.2⟩)
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul, width]
      ring

theorem mass_twice (hp : P.onInterval 0 1) :
    2 * P.mass = ∑ i ∈ Finset.range P.cells, P.width i ^ 2 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := P.cells) (a := P.cut)
    (fun _ _ => P.lag_int _ _)
  rw [hp.1,hp.2.1] at h
  rw [mass, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [lag_cell hp (Finset.mem_range.mp hi)]; ring

theorem width_sum (hp : P.onInterval 0 1) :
    ∑ i ∈ Finset.range P.cells, P.width i = 1 := by
  simp only [width, Finset.sum_range_sub, hp.1, hp.2.1, sub_zero]

theorem mass_lower (hp : P.onInterval 0 1) : 1 ≤ (P.cells : ℝ) * (2 * P.mass) := by
  rw [mass_twice hp]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range P.cells) (fun _ => (1 : ℝ)) P.width
  simpa only [one_mul, one_pow, width_sum hp, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_range] using h

theorem mass_upper {δ : ℝ} (hp : P.onInterval 0 1) (hf : P.fine δ) : 2 * P.mass ≤ δ := by
  rw [mass_twice hp]
  calc
    _ ≤ ∑ i ∈ Finset.range P.cells, δ * P.width i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hf i hi') (sub_nonneg.mpr (hp.2.2 _ hi').le)
    _ = δ := by rw [← Finset.mul_sum, width_sum hp, mul_one]

end Mesh
end Crossing

