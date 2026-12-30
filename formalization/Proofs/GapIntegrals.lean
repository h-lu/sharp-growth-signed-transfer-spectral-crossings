module

public import Proofs.SpectralBands

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

def actionAt (A : Path n) (i : ℕ) (x t : ℝ) := ∫ y in t..x, alpha (A y) i

theorem Groups.valid.low_lt (h : G.valid) (hi : i < G.count) : G.q i - 1 < n :=
  (Nat.sub_lt (h.q_pos hi) Nat.one_pos).trans_le (G.q_le i)

theorem Groups.valid.high_lt (h : G.valid) (hi : i < G.count) : (G.before i).card < n := by
  have hh := G.q_le i
  rw [Groups.q_eq] at hh
  exact (Nat.lt_add_of_pos_right (h.size_pos hi)).trans_le hh

theorem Groups.valid.head_ne (h : G.valid) (hi : i < G.count) : Nonempty (G.headRows i) :=
  Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (h.q_pos hi))

theorem Groups.valid.tail_ne (h : G.valid) (hi : i < G.last) : Nonempty (G.tailRows i) := by
  obtain ⟨v,hv⟩ := h.2.2.2 _ h.last_lt
  exact ⟨v,Groups.mem_tail.mpr (hv ▸ hi)⟩

namespace separated
variable (h : separated G A a c b M L g)
include h

theorem alphaInt (hi : i < n) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    IntervalIntegrable (fun y => alpha (A y) i) volume t x := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx.1]
  exact (continuous_alpha hi).comp_continuousOn
    (h.smooth.continuousOn.mono (Icc_subset_Icc ht.1 hx.2))

theorem action_anti (hij : i ≤ j) (hj : j < n) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    actionAt A j x t ≤ actionAt A i x t :=
  intervalIntegral.integral_mono_on hx.1 (h.alphaInt hj ht hx)
    (h.alphaInt (hij.trans_lt hj) ht hx) (fun _ _ =>
      alpha_anti _ (show i < n from hij.trans_lt hj) hj hij)

theorem gapInt (hi : i < G.last) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    IntervalIntegrable (gap G A i) volume t x :=
  (h.alphaInt (h.groups.low_lt (hi.trans h.groups.last_lt)) ht hx).sub
    (h.alphaInt (h.groups.q_lt hi) ht hx)

theorem gap_action (hi : i < G.last) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    gapIntegral G A t i x = actionAt A (G.q i-1) x t - actionAt A (G.q i) x t :=
  intervalIntegral.integral_sub (h.alphaInt (h.groups.low_lt (hi.trans h.groups.last_lt)) ht hx)
    (h.alphaInt (h.groups.q_lt hi) ht hx)

theorem gap_lower (hi : i < G.last) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    g*(x-t) ≤ gapIntegral G A t i x := by
  have h0 := intervalIntegral.integral_mono_on hx.1
    (intervalIntegrable_const (c := g)) (h.gapInt hi ht hx)
    (fun y hy => h.gap_le (show y ∈ Icc c b from ⟨ht.1.trans hy.1,hy.2.trans hx.2⟩) hi)
  simpa [gapIntegral,mul_comm] using h0

theorem gap_split (hi : i < G.last) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    gapIntegral G A c i t + gapIntegral G A t i x = gapIntegral G A c i x :=
  intervalIntegral.integral_add_adjacent_intervals
    (h.gapInt hi (left_mem_Icc.mpr h.cb.le) ht) (h.gapInt hi ht hx)

theorem high_le (_hi : i < G.last) (hj : j < G.count) (hij : i < j)
    (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    BlockFlows.high G A j x t ≤ actionAt A (G.q i) x t :=
  h.action_anti (Groups.valid.between G hij) (h.groups.high_lt hj) ht hx

theorem low_le (hi : i < G.last) (hji : j ≤ i)
    (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    actionAt A (G.q i-1) x t ≤ BlockFlows.low G A j x t :=
  h.action_anti (Nat.sub_le_sub_right (G.q_mono hji) 1)
    (h.groups.low_lt (hi.trans h.groups.last_lt)) ht hx

theorem cross (hi : i < G.count) (hji : j < i)
    (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    g*(x-t) ≤ BlockFlows.low G A j x t - BlockFlows.high G A i x t := by
  have hl : j < G.last := hji.trans_le (Nat.le_sub_one_of_lt hi)
  have hg := h.gap_lower hl ht hx
  rw [h.gap_action hl ht hx] at hg
  exact hg.trans (sub_le_sub le_rfl (h.high_le hl hi hji ht hx))

end separated

theorem rect_diag_bound {I : Rows n} [Nonempty I] {Z : Mat n} (hd : G.diag Z = Z)
    (hk : 0 ≤ K) (h : ∀ i ∈ I, ‖block G Z (G.group i)‖ ≤ K) :
    ‖rect Z I I‖ ≤ matrixCost n * K := by
  apply rect_bound hk
  intro i hi j _
  by_cases he : G.group i = G.group j
  · exact (entry_le (block G Z (G.group i)) ⟨i,Groups.mem_part.mpr rfl⟩
      ⟨j,Groups.mem_part.mpr he.symm⟩).trans (h _ hi)
  rw [Groups.diag_iff.mp hd i j he,norm_zero]
  exact hk

end Crossing
