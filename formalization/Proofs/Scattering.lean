module

public import Proofs.TailIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Whole
open Tail
variable [NeZero n]

def controlled (A : Path n) (K : ℝ) :=
  0 < K ∧ Continuous A ∧ ∀ t, ‖A t‖ ≤ K * shape t

def right (A : Path n) := limUnder atTop (fun x => U A 1 x 0)
def left (A : Path n) := limUnder atBot (fun y => U A 1 0 y)
def total (A : Path n) := right A * left A
def cap (n : ℕ) (K : ℝ) := cost n (mass K)
def remainder (n : ℕ) (K : ℝ) := mass (K * cap n K)

theorem cap_pos (n : ℕ) (K : ℝ) : 0 < cap n K := cost_pos _ _

namespace controlled
variable (h : controlled A K)
include h

omit [NeZero n] in
theorem int : Integrable A := Tail.integrable h.1 h.2.1 h.2.2

theorem upper (x t : ℝ) : ‖U A 1 x t‖ ≤ cap n K :=
  bound h.int (Tail.mass_le h.1 h.2.1 h.2.2) _ _

theorem direct (x : ℝ) : ‖A x * U A 1 x 0‖ ≤ K * cap n K * shape x := by
  rw [mul_right_comm K]
  exact (norm_mul_le ..).trans (mul_le_mul (h.2.2 x) (h.upper _ _) (norm_nonneg _)
    (mul_pos h.1 (shape_pos _)).le)

theorem backward (x : ℝ) : ‖-(U A 1 0 x * A x)‖ ≤ K * cap n K * shape x := by
  rw [norm_neg,mul_comm K,mul_assoc]
  exact (norm_mul_le ..).trans (mul_le_mul (h.upper _ _) (h.2.2 x) (norm_nonneg _) (cap_pos _ _).le)

theorem direct_tail : Tendsto (fun x => U A 1 x 0) atTop (𝓝 (right A)) ∧
    ∀ x ≥ (0:ℝ), ‖U A 1 x 0 - right A‖ ≤ remainder n K * decay x := by
  obtain ⟨z,ht,ha⟩ := Tail.top (mul_pos h.1 (cap_pos n K))
    (h.2.1.mul (cont h.2.1 1 0)) (fun t => forward_one h.2.1 t 0) h.direct
  rw [right,ht.limUnder_eq]
  exact ⟨ht,ha⟩

theorem backward_tail : Tendsto (fun y => U A 1 0 y) atBot (𝓝 (left A)) ∧
    ∀ y ≤ (0:ℝ), ‖U A 1 0 y - left A‖ ≤ remainder n K * decay y := by
  obtain ⟨z,ht,ha⟩ := Tail.bot (mul_pos h.1 (cap_pos n K))
    (((cont_rev h.2.1 1 0).mul h.2.1).neg) (fun t => reverse_one h.2.1 t 0) h.backward
  rw [left,ht.limUnder_eq]
  exact ⟨ht,ha⟩

theorem right_le : ‖right A‖ ≤ cap n K :=
  le_of_tendsto h.direct_tail.1.norm (Eventually.of_forall fun _ => h.upper _ _)

theorem left_le : ‖left A‖ ≤ cap n K :=
  le_of_tendsto h.backward_tail.1.norm (Eventually.of_forall fun _ => h.upper _ _)

theorem tendsto : Tendsto (fun w : ℝ × ℝ => U A 1 w.1 w.2) (atTop ×ˢ atBot) (𝓝 (total A)) :=
  ((h.direct_tail.1.comp tendsto_fst).mul (h.backward_tail.1.comp tendsto_snd)).congr'
    (Eventually.of_forall fun w => chain h.2.1 1 w.1 0 w.2)

theorem inverse_limit : ∃ X : Mat n,
    Tendsto (fun w : ℝ × ℝ => U A 1 w.2 w.1) (atTop ×ˢ atBot) (𝓝 X) := by
  obtain ⟨z,hz,_⟩ := Tail.bot (mul_pos h.1 (cap_pos n K))
    (h.2.1.mul (cont h.2.1 1 0)) (fun t => forward_one h.2.1 t 0) h.direct
  obtain ⟨w,hw,_⟩ := Tail.top (mul_pos h.1 (cap_pos n K))
    (((cont_rev h.2.1 1 0).mul h.2.1).neg) (fun t => reverse_one h.2.1 t 0) h.backward
  exact ⟨z*w,((hz.comp tendsto_snd).mul (hw.comp tendsto_fst)).congr'
    (Eventually.of_forall fun t => chain h.2.1 1 t.2 0 t.1)⟩

theorem total_bound : invBound (total A) (cap n K) := by
  obtain ⟨X,hx⟩ := h.inverse_limit
  have ht := h.tendsto.mul hx
  have hc : Tendsto (fun _ : ℝ × ℝ => (1 : Mat n)) (atTop ×ˢ atBot) (𝓝 (total A * X)) :=
    ht.congr' (Eventually.of_forall fun w => invert h.2.1 1 w.1 w.2)
  have he : total A * X = 1 := tendsto_nhds_unique hc tendsto_const_nhds
  exact ⟨Matrix.det_ne_zero_of_right_inverse he,le_of_tendsto h.tendsto.norm
    (Eventually.of_forall fun _ => h.upper _ _),by
      rw [Matrix.inv_eq_right_inv he]
      exact le_of_tendsto hx.norm (Eventually.of_forall fun _ => h.upper _ _)⟩

theorem total_real (hr : ∀ t, realMat (A t)) : realMat (total A) := by
  rw [← conjugate_fixed]
  have hc := ((conjugate n).continuous.tendsto (total A)).comp h.tendsto
  exact tendsto_nhds_unique (hc.congr' (f₂ := fun w : ℝ × ℝ => U A 1 w.1 w.2)
    (Eventually.of_forall fun w : ℝ × ℝ => (conjugate_fixed _).mpr (real h.2.1 hr 1 w.1 w.2))) h.tendsto

end controlled
end Whole

namespace Passage
variable [NeZero n]
theorem connector_eq (h : Whole.controlled P.central K) : P.connector = Whole.total P.central :=
  h.tendsto.limUnder_eq

theorem connected (h : Whole.controlled P.central K) (hr : ∀ t, realMat (P.central t))
    (hc : 2 * Whole.cap n K ≤ C) : P.hasConnection C := by
  rw [hasConnection,connector_eq h]
  have hh := h.total_bound
  exact ⟨h.int,h.tendsto,h.total_real hr,hh.1,(add_le_add hh.2.1 hh.2.2).trans
    (by rwa [← two_mul])⟩

end Passage
end Crossing

