module

public import Proofs.Energy
public import Proofs.CellMass

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Real
variable {n j i : ℕ} {a b x t ε : ℝ} {P : Mesh} {A Y : Path n}

theorem interval_sub {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : IntervalIntegrable g volume a b) (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    IntervalIntegrable g volume t x :=
  hg.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2) (mem_uIcc_of_le hx.1 hx.2))

theorem Evolves.restrictIcc (hy : Evolves A ε a b Y) (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    Evolves A ε t x Y :=
  ⟨hy.1.mono (uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2)
    (mem_uIcc_of_le (ht.1.trans hx.1) hx.2)),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht.1 hx.2) hy.2⟩

namespace Mesh.onInterval

theorem cut_mem (hp : P.onInterval a b) (hi : i ≤ P.cells) : P.cut i ∈ Icc a b := by
  have h0 : i ∈ Icc 0 P.cells := ⟨Nat.zero_le _,hi⟩
  exact ⟨hp.1 ▸ hp.cut_mono (left_mem_Icc.mpr (Nat.zero_le _)) h0 (Nat.zero_le _),
    hp.2.1 ▸ hp.cut_mono h0 (right_mem_Icc.mpr (Nat.zero_le _)) hi⟩

theorem cell_sub (hp : P.onInterval a b) (hi : i < P.cells) :
    Icc (P.cut i) (P.cut (i+1)) ⊆ Icc a b :=
  Icc_subset_Icc (hp.cut_mem hi.le).1 (hp.cut_mem hi).2

theorem chain {v g : ℝ → ℝ} {cost : ℕ → ℝ} (hp : P.onInterval a b)
    (hg : IntervalIntegrable g volume a b) (hv : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hc : ∀ i < P.cells, 0 ≤ cost i)
    (step : ∀ i < P.cells, intervalPairs (P.cut i) (P.cut (i+1)) fun x t =>
      v x ≤ exp ((∫ u in t..x, g u) + cost i) * v t)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) :
    v x ≤ exp ((∫ u in t..x, g u) + ∑ i ∈ Finset.range P.cells, cost i) * v t := by
  have hvt := hv t ht
  have hs : ∀ k ≤ P.cells, x ≤ P.cut k →
      v x ≤ exp ((∫ u in t..x, g u) + ∑ i ∈ Finset.range k, cost i) * v t := by
    intro k hk h
    induction k generalizing x with
    | zero =>
      rw [hp.1] at h
      have he := le_antisymm (h.trans ht.1) hx.1
      simp [he]
    | succ k ih =>
      have hm := hp.cut_mem (Nat.le_of_succ_le hk)
      have hh : k < P.cells := hk
      have hs := hc k hh
      rw [Finset.sum_range_succ]
      rcases le_total x (P.cut k) with he|he
      · apply (ih ⟨hx.1,hx.2⟩ hh.le he).trans
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hvt
      rcases le_total (P.cut k) t with hl|hl
      · apply (step k hh t ⟨hl,hx.1.trans h⟩ x ⟨hx.1,h⟩).trans
        have hsum := Finset.sum_nonneg (s := Finset.range k)
          (fun i hi => hc i ((Finset.mem_range.mp hi).trans hh))
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hvt
      · have hprev := ih ⟨hl,hm.2⟩ hh.le le_rfl
        have hnext := step k hh _ (left_mem_Icc.mpr (hp.2.2 k hh).le) x ⟨he,h⟩
        apply (hnext.trans (mul_le_mul_of_nonneg_left hprev (exp_pos _).le)).trans_eq
        rw [← mul_assoc,← exp_add,← intervalIntegral.integral_add_adjacent_intervals
          (interval_sub hg ht hm) (interval_sub hg hm ⟨ht.1.trans hx.1,hx.2⟩)]
        ring_nf
  exact hs _ le_rfl (hp.2.1.symm ▸ hx.2)

end Mesh.onInterval


theorem vol_change {G H : Mat n} (hj : j ≤ n) (hH : H.det ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hh : ‖G * H⁻¹‖ ≤ exp c) (Z : Mat n) :
    vol j (G * Z) ≤ exp (n*c) * vol j (H * Z) := by
  have he : G*Z = G*H⁻¹*(H*Z) := by
    rw [mul_assoc,← mul_assoc H⁻¹ H,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH),one_mul]
  rw [he]
  apply (vol_mul_le _ _ _).trans
  rw [exp_nat_mul]
  exact mul_le_mul_of_nonneg_right ((vol_le_pow _ hj).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hh _).trans
      (pow_le_pow_right₀ (one_le_exp_iff.mpr hc) hj))) (norm_nonneg _)

theorem volume_switch {G H G' H' X Y : Mat n} (hj : j ≤ n) {c d q : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hi : H.det ≠ 0) (hi' : G'.det ≠ 0)
    (h1 : ‖G * H⁻¹‖ ≤ exp c) (h2 : ‖H' * G'⁻¹‖ ≤ exp d)
    (hs : vol j (H*X) ≤ exp q * vol j (H'*Y)) :
    vol j (G*X) ≤ exp (q + n*(c+d)) * vol j (G'*Y) := by
  apply (vol_change hj hi hc h1 X).trans
  apply (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
    (vol_change hj hi' hd h2 Y) (exp_pos q).le)) (exp_pos _).le).trans_eq
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  ring_nf

/-- Coordinate choices need not be continuous across the cuts. -/
theorem chain_volume {T : Path n} {g : ℝ → ℝ} {e K d : ℝ} {m : ℕ}
    (hp : P.onInterval a b) (hg : IntervalIntegrable g volume a b)
    (hj : j ≤ n) (he : 0 ≤ e) (hK : 1 ≤ K) (hd : 0 < d)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) (hinit : Y t = 1)
    (hT : ∀ y ∈ Icc a b, (T y).det ≠ 0 ∧ ‖(T y)⁻¹‖ ≤ K ∧ ‖T y‖ ≤ K / d^(m-1))
    (step : ∀ i < P.cells, intervalPairs (P.cut i) (P.cut (i+1)) fun u v =>
      vol j (T u * Y u) ≤ exp ((∫ w in v..u, g w) + e) * vol j (T v * Y v)) :
    vol j (Y x) ≤ K^(2*n)/d^(j*(m-1)) * exp ((∫ u in t..x, g u) + P.cells * e) := by
  have H := hp.chain (v := fun u => vol j (T u * Y u)) (cost := fun _ => e) hg
    (fun _ _ => norm_nonneg _) (fun _ _ => he) step ht hx
  have hk0 : 0 < K := zero_lt_one.trans_le hK
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hinit,mul_one] at H
  obtain ⟨hi,hi',-⟩ := hT x ⟨ht.1.trans hx.1,hx.2⟩
  have h1 : vol j (T x)⁻¹ ≤ K^n := (vol_le_pow _ hj).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hi' _).trans (pow_le_pow_right₀ hK hj))
  have h2 : vol j (T t) ≤ K^n/d^(j*(m-1)) := by
    apply (vol_le_pow _ hj).trans
    apply (pow_le_pow_left₀ (norm_nonneg _) (hT t ht).2.2 j).trans
    rw [div_pow,← pow_mul,mul_comm (m-1)]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hK hj) (by positivity)
  have hi'' : Y x = (T x)⁻¹ * (T x * Y x) := by
    rw [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),one_mul]
  rw [hi'']
  apply (vol_mul_le _ _ _).trans
  apply (mul_le_mul h1 (H.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))
    (norm_nonneg _) (by positivity)).trans_eq
  rw [two_mul,pow_add]
  ring

end Crossing
