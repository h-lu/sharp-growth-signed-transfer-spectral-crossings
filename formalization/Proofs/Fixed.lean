module

public import Proofs.Propagation
public import Proofs.Frame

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

open Adapt
variable {B X : Mat n}

def size (P : Mesh) (A : Path n) (δ : ℝ) : Prop :=
  ∀ i < P.cells, ∀ u ∈ Icc (P.cut i) (P.cut (i+1)), ‖A u - A (P.cut i)‖ ≤ δ

namespace Fixed
variable (W : Bounds n m M ρ)

def pairing := 2 * (matchFactor n * W.defect)
def change := changeCost n (pairing W)
def jump := (n:ℝ) * (change W + change W)
def spectral := (n:ℝ) * (matchFactor n * W.defect) + compoundCost n * W.defect
def perturb := compoundCost n * (W.maxSize * invCost n)
def cost (D : ℝ) := max 1 (max (D * jump W) (max (invCost n) (max W.maxSize
  (max (spectral W) (perturb W)))))

theorem pairing_nonneg : 0 ≤ pairing W := by
  have := matchFactor_nonneg n
  have := W.defect_pos
  unfold pairing
  positivity

theorem change_nonneg : 0 ≤ change W := changeCost_nonneg n (pairing_nonneg W)
theorem jump_nonneg : 0 ≤ jump W :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (change_nonneg W) (change_nonneg W))

theorem cost_spec (D : ℝ) :
    1 ≤ cost W D ∧ D*jump W ≤ cost W D ∧ invCost n ≤ cost W D ∧ W.maxSize ≤ cost W D ∧
    spectral W ≤ cost W D ∧ perturb W ≤ cost W D := by
  suffices h : cost W D ≤ cost W D by
    conv_lhs at h => unfold cost
    simpa only [max_le_iff] using h
  exact le_rfl

theorem scale_facts (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) :
    R*d ∈ Ioc (0:ℝ) 1 ∧ d ≤ R*d ∧ 1 ≤ R := by
  have h := le_trans (by norm_num : (1:ℝ) ≤ 2) hR.1
  have h' := zero_lt_one.trans_le h
  exact ⟨⟨mul_pos h' hd,(le_div_iff₀ hd).mp hR.2⟩,le_mul_of_one_le_left hd.le h,h⟩

theorem scaled_size (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) (hz : ‖ζ‖ ≤ R)
    (hs : ‖X-B‖ ≤ W.radius*d^m) :
    ‖X-B‖ ≤ (R*d)^m ∧ ‖B + ζ • (X-B) - B‖ ≤ (R*d)^m ∧ W.Close B X (R*d) := by
  obtain ⟨hη,hle,hr⟩ := scale_facts hd hR
  have h1 := hs.trans (mul_le_of_le_one_left (pow_nonneg hd.le _) W.radius_le)
  refine ⟨h1.trans (pow_le_pow_left₀ hd.le hle _), ?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,mul_pow]
    exact mul_le_mul (hz.trans (le_self_pow₀ hr (Nat.ne_of_gt W.order))) h1 (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hr) _)
  · exact hs.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hd.le hle _).trans
      (pow_le_pow_of_le_one hη.1.le hη.2 (Nat.sub_le m 1))) W.radius_pos.le)


theorem near (hB : Good m M ρ B) (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) (hz : ‖ζ‖ ≤ R)
    (hs : ‖X-B‖ ≤ W.radius*d^m) (F : Frame B (R*d)) (hj : j ≤ n)
    (hK : spectral W ≤ K) :
    Dissipates j (F.S B * (B + ζ • (X-B)) * (F.S B)⁻¹) (sigma j X + K*(R*d)) := by
  obtain ⟨hη,-,-⟩ := scale_facts hd hR
  obtain ⟨hx,hy,-⟩ := scaled_size W hd hR hz hs
  have hp := W.paired_fixed hB hη F hx
  have h := near_diagonal hp (W.approx_fixed hB hη F hy) hj
  apply h.mono
  have hc : 0 ≤ matchFactor n * W.defect * (R*d) := mul_nonneg
    (mul_nonneg (matchFactor_nonneg _) W.defect_pos.le) hη.1.le
  have hm := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj) hc
  have hh := mul_le_mul_of_nonneg_right hK hη.1.le
  unfold spectral at hh
  linarith

theorem norm_estimate (hB : Good m M ρ B) (hd : 0 < d)
    (hR : R ∈ Icc 2 (1/d)) (F : Frame B (R*d)) : ‖F.S B‖ ≤ W.maxSize / d^(m-1) := by
  obtain ⟨hη,hle,-⟩ := scale_facts hd hR
  exact (W.frame_bound hB hη F).trans (div_le_div_of_nonneg_left
    W.size_pos.le (by positivity) (pow_le_pow_left₀ hd.le hle _))

theorem error_cost (hB : Good m M ρ B) (hd : 0 < d)
    (hR : R ∈ Icc 2 (1/d)) (F : Frame B (R*d)) (hK : perturb W ≤ K) :
    compoundCost n * (‖F.S B‖ * ‖(F.S B)⁻¹‖) ≤ K / d^(m-1) := by
  have hm := mul_le_mul (norm_estimate W hB hd hR F) (F.inverse_le (scale_facts hd hR).1.1)
    (norm_nonneg _) (div_nonneg W.size_pos.le (by positivity))
  apply (mul_le_mul_of_nonneg_left hm (compoundCost_pos n).le).trans
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hK (by positivity)

theorem switch (hB : Good m M ρ B) (hX : Good m M ρ X) (hd : 0 < d)
    (hR : R ∈ Icc 2 (1/d)) (hs : ‖X-B‖ ≤ W.radius*d^m)
    (F : Frame B (R*d)) (G : Frame X (R*d)) :
    ‖G.S X * (F.S B)⁻¹‖ ≤ exp (change W) ∧ ‖F.S B * (G.S X)⁻¹‖ ≤ exp (change W) := by
  have hη := (scale_facts hd hR).1
  obtain ⟨hx,_,hc⟩ := scaled_size W hd hR (le_trans (norm_zero (E := ℂ)).le
    (zero_le_one.trans (scale_facts hd hR).2.2)) hs
  have hp := W.matched hB hη F hx
  have hc' : W.Close X B (R*d) := by rw [Bounds.Close,norm_sub_rev]; exact hc
  have hs' : change W ≤ exp (change W) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  exact ⟨(W.change_bound hB hη (pairing_nonneg W) hp hc F G).trans hs',
    (W.change_bound hX hη (pairing_nonneg W) hp.symm hc' G F).trans hs'⟩


theorem cell (hp : P.onInterval a b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ u ∈ Icc a b, Good m M ρ (A u)) (hs : size P A (W.radius*d^m))
    (he : 0 < ε) (hd : 0 < d) (hR : R ∈ Icc 2 (1/d))
    (hK : spectral W ≤ K) (hK' : perturb W ≤ K) (hz : ‖ζ‖ ≤ R)
    (hE : IntervalIntegrable E volume a b) (hj : j ∈ Icc 1 n)
    (hY : Evolves (drive P A E ζ) ε a b Y) (F : ∀ u, Frame (A u) (R*d))
    (hi : i < P.cells) (ht : t ∈ Icc (P.cut i) (P.cut (i+1))) (hx : x ∈ Icc t (P.cut (i+1))) :
    vol j ((F x).S (A x) * Y x) ≤
      exp ((∫ w in t..x, rate A E m j ε d (R*d) K w) + jump W) * vol j ((F t).S (A t) * Y t) := by
  let B := A (P.cut i)
  let G := F (P.cut i)
  have hB := ha _ (hp.cut_mem hi.le)
  obtain ⟨ht',hx'⟩ := inside_cell hp hi ht hx
  have hx'' := (show x ∈ Icc a b from ⟨ht'.1.trans hx.1,hx'.2⟩)
  have hv : x ∈ Icc (P.cut i) (P.cut (i+1)) := ⟨ht.1.trans hx.1,hx.2⟩
  have hsw := fun u hu => switch W hB (ha u (hp.cell_sub hi hu)) hd hR (hs i hi u hu) G (F u)
  apply volume_switch hj.2 (change_nonneg W) (change_nonneg W) G.det_ne (F t).det_ne
    (hsw x hv).1 (hsw t ht).2
  have hg := interval_sub (rate_int hA hp.le hE m j ε d (R*d) K) ht' hx''
  apply transformed_energy (P := fun _ => G.S B) hx.1 (hY.restrictIcc ht' hx')
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval hg
  filter_upwards [ae_interior] with u hu
  have hu' : u ∈ Ico (P.cut i) (P.cut (i+1)) := ⟨ht.1.trans hu.1.le,hu.2.trans_le hx.2⟩
  refine ⟨0,hasDerivAt_const _ _,G.det_ne,?_⟩
  rw [zero_mul,zero_add,drive_on hp hi A E ζ hu']
  exact drive_inner he hj.2
    (near W hB hd hR hz (hs i hi u (Ico_subset_Icc_self hu')) G hj.2 hK)
    (error_cost W hB hd hR G hK') _

theorem uniform [NeZero n] {D : ℝ}
    (hp : P.onInterval a b) (hL : b-a ≤ L) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ u ∈ Icc a b, Good m M ρ (A u)) (hs : size P A (W.radius*d^m))
    (he : 0 < ε) (hd : 0 < d) (hcount : (P.cells:ℝ) ≤ D*d/ε) :
    estimate P A m a b ε d (expense n (cost W D) L) := by
  obtain ⟨hK,h1,h2,h3,h4,h5⟩ := cost_spec W D
  have hc : P.cells * jump W ≤ cost W D * d/ε := by
    apply (mul_le_mul_of_nonneg_right hcount (jump_nonneg W)).trans
    rw [div_mul_eq_mul_div,mul_right_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd.le) he.le
  apply assemble hp hL hA he hd hK (jump_nonneg W) hc
  intro R hR
  have hη := (scale_facts hd hR).1
  let F := fun y => Classical.choice (frame_exists (A y) hη.1)
  refine ⟨fun y => (F y).S (A y),fun y hy => ⟨(F y).det_ne,((F y).inverse_le hη.1).trans h2,
    (norm_estimate W (ha y hy) hd hR (F y)).trans
      (div_le_div_of_nonneg_right h3 (by positivity))⟩,?_⟩
  intro ζ hz E hE j hj Y hY i hi t ht x hx
  exact cell W hp hA ha hs he hd hR h4 h5 hz hE hj hY F hi ht hx

end Fixed
end Propagation
end Crossing
