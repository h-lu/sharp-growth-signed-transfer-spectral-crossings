module

public import Proofs.Mobile
public import Proofs.Truncate

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Moving
open Real Adapt Cluster Propagation
variable {n m j i : ℕ} {M L ρ s ε d R η K C a b x t : ℝ}
  {A E Y : Path n} {P : Mesh} {ζ : ℂ} {B X V U D : Mat n}
variable (W : Bounds n m M ρ) (T : Tests n m M ρ)

def cost (D : ℝ) := max 1 (max D (max (D*jump n (max 1 T.C))
  (max (invCost n) (max W.maxSize (max (spectral n (max 1 T.C)+motion W) (perturb W))))))

theorem cost_spec (D : ℝ) :
    1 ≤ cost W T D ∧ D ≤ cost W T D ∧ D*jump n (max 1 T.C) ≤ cost W T D ∧
      invCost n ≤ cost W T D ∧ W.maxSize ≤ cost W T D ∧
      spectral n (max 1 T.C)+motion W ≤ cost W T D ∧ perturb W ≤ cost W T D := by
  suffices h : cost W T D ≤ cost W T D by
    conv_lhs at h => unfold cost
    simpa only [max_le_iff] using h
  exact le_rfl

theorem uniform [NeZero n] {D : ℝ} (hm : 1 < m) (hs : 1 < s)
    (ha : admissible m s M L ρ a b A) (hp : P.onInterval a b) (hf : Partition.Fits W T A P d)
    (he : 0 < ε) (hd : 0 < d) (hed : ε ≤ d^m) (hcount : (P.cells:ℝ) ≤ D*d/ε) :
    estimate P A m a b ε d (expense n (cost W T D) L) := by
  obtain ⟨hK,-,h1,h2,h3,h4,h5⟩ := cost_spec W T D
  have hj := jump_nonneg n (zero_lt_one.trans_le (le_max_left 1 T.C))
  have hc : P.cells * jump n (max 1 T.C) ≤ cost W T D * d/ε := by
    apply (mul_le_mul_of_nonneg_right hcount hj).trans
    rw [div_mul_eq_mul_div,mul_right_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd.le) he.le
  apply assemble hp ha.2.1 ha.2.2.1.continuous he hd hK hj hc
  intro R hR
  have hη := (Fixed.scale_facts hd hR).1
  let F := fun y => Classical.choice (frame_exists (A y) hη.1)
  refine ⟨fun y => (F y).S (A y),fun y hy => ⟨(F y).det_ne,((F y).inverse_le hη.1).trans h2,
    (Fixed.norm_estimate W (ha.good y hy) hd hR (F y)).trans
      (div_le_div_of_nonneg_right h3 (by positivity))⟩,?_⟩
  intro ζ hz E hE j hj Y hY i hi t ht x hx
  exact cell W T hm hs ha hp hf he hd hed hR hz h4 h5 hE hj hY F hi ht hx

theorem smooth_grids (h : parameters n m s M L ρ) (hm : 1 < m) (hs : 1 < s) :
    Grids n m s M L ρ := by
  have hn := h.2.1
  obtain ⟨hM,hL,hr⟩ := h.bounds
  have : NeZero n := ⟨Nat.ne_zero_of_lt h.pos⟩
  obtain ⟨W⟩ := bounds_exist n m M hr hm.le
  obtain ⟨T⟩ := tests_exist n m M hr hm hn
  obtain ⟨D,-,hD⟩ := Partition.build W T hm (s := s) ⟨hs,h.2.2.2.1⟩ hM hL
  obtain ⟨hK,hK',-⟩ := cost_spec W T D
  have hx := expense_ge n (cost W T D) L
  refine ⟨_,hK.trans hx,?_⟩
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  intro a b A ha
  obtain ⟨P,hp,hf,hc⟩ := hD ε he he'.le a b A ha
  have hd := scale_pos m s he
  refine ⟨P,hp,?_,uniform W T hm hs ha hp hf he hd (eps_le_scale_pow hm he he'.le s) hc⟩
  rw [Mesh.budget,ite_eq_right hm.ne']
  exact hc.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hK'.trans hx) hd.le) he.le)

end Moving

open Propagation
theorem all_grids {n m : ℕ} {s M L ρ : ℝ} (h : parameters n m s M L ρ) :
    Grids n m s M L ρ := by
  rcases h.1.eq_or_lt with he|hm
  · subst m
    exact simple_grids h
  rcases le_or_gt s 1 with hs|hs
  · exact holder_grids h hm hs
  · exact Moving.smooth_grids h hm hs

end Crossing
