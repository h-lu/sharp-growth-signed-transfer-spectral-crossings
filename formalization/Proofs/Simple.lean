module

public import Proofs.Sparse
public import Proofs.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Simple
open Adapt Propagation Real
variable {n i j : ℕ} {M ρ K H C a b L ε R d x t : ℝ} {X B : Mat n}
  {A E T Y : Path n} {P : Mesh} {ζ : ℂ}

def defect (n : ℕ) (K H : ℝ) := matrixCost n * K * H
def spectral (n : ℕ) (K H : ℝ) :=
  (n:ℝ) * (matchFactor n * defect n K H) + compoundCost n * defect n K H
def perturb (n : ℕ) (K : ℝ) := compoundCost n * (matrixCost n * K)
def jump (n : ℕ) (K ρ H : ℝ) :=
  (n:ℝ) * (Chart.cost n K ρ * H + Chart.cost n K ρ * H)
def cost (n : ℕ) (K ρ H L : ℝ) :=
  max 1 (max ((1+L)*jump n K ρ H) (max K (max (matrixCost n)
  (max (spectral n K H) (perturb n K)))))

theorem cost_spec :
    1 ≤ cost n K ρ H L ∧ (1+L)*jump n K ρ H ≤ cost n K ρ H L ∧
    K ≤ cost n K ρ H L ∧ matrixCost n ≤ cost n K ρ H L ∧
    spectral n K H ≤ cost n K ρ H L ∧ perturb n K ≤ cost n K ρ H L := by
  suffices h : cost n K ρ H L ≤ cost n K ρ H L by
    conv_lhs at h => unfold cost
    simpa only [max_le_iff] using h
  exact le_rfl

theorem Chart.approx (F : Chart B K)
    (h : ‖X-B‖ ≤ H*(R*d)) :
    ‖F.S * X * F.S⁻¹ - Matrix.diagonal F.u‖ ≤ defect n K H * (R*d) := by
  rw [← F.transform,← sub_mul,← mul_sub]
  apply (norm_mul_le _ _).trans
  unfold defect
  rw [mul_assoc (matrixCost n * K),mul_right_comm]
  have := matrixCost_pos n
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul F.norm_bound h
    (norm_nonneg _) this.le)) F.bound (norm_nonneg _)
      (mul_nonneg this.le ((norm_nonneg _).trans h))

theorem near (F : Chart B K) (hK : 0 < K) (hH : 0 < H)
    (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) (hz : ‖ζ‖ ≤ R)
    (hs : ‖X-B‖ ≤ H*d) (hj : j ≤ n) (hc : spectral n K H ≤ C) :
    Dissipates j (F.S * (B + ζ • (X-B)) * F.S⁻¹) (sigma j X + C*(R*d)) := by
  obtain ⟨hη,hle,-⟩ := Fixed.scale_facts hd hR
  have hp : 0 < defect n K H := mul_pos (mul_pos (matrixCost_pos _) hK) hH
  have h1 := similarity_pair (mul_pos hp hη.1) F.inverse
    (F.approx (hs.trans (mul_le_mul_of_nonneg_left hle hH.le)))
  have h2 : ‖B + ζ • (X-B) - B‖ ≤ H*(R*d) := by
    rw [add_sub_cancel_left,norm_smul,mul_left_comm]
    exact mul_le_mul hz hs (norm_nonneg _) ((norm_nonneg _).trans hz)
  apply (near_diagonal h1 (F.approx h2) hj).mono
  have hm := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj)
    (mul_nonneg (matchFactor_nonneg n) (mul_pos hp hη.1).le)
  have hh := mul_le_mul_of_nonneg_right hc hη.1.le
  unfold spectral at hh
  linarith

theorem switch (F : Chart B K) (G : Chart X K)
    (hr : 0 < ρ) (hK : 0 < K) (hb : Good 1 M ρ B) (hx : Good 1 M ρ X)
    (hs : ‖X-B‖ ≤ H*d) :
    ‖G.S * F.S⁻¹‖ ≤ exp (Chart.cost n K ρ * H * d) ∧
    ‖F.S * G.S⁻¹‖ ≤ exp (Chart.cost n K ρ * H * d) := by
  have hh : 1 + Chart.cost n K ρ * ‖X-B‖ ≤ exp (Chart.cost n K ρ * H * d) := by
    rw [add_comm,mul_assoc]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hs
      (Chart.cost_nonneg _ hr hK.le)) _).trans (add_one_le_exp _)
  refine ⟨(G.comparison F hr hK.le hx.2 hb.2).trans hh,?_⟩
  rw [norm_sub_rev] at hh
  exact (F.comparison G hr hK.le hb.2 hx.2).trans hh

theorem cell (hp : P.onInterval a b) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ u ∈ Icc a b, Good 1 M ρ (A u)) (hs : size P A (H*d))
    (hr : 0 < ρ) (hK : 0 < K) (hH : 0 < H)
    (he : 0 < ε) (hd : 0 < d) (hR : R ∈ Icc 2 (1/d))
    (hc : spectral n K H ≤ C) (hc' : perturb n K ≤ C) (hz : ‖ζ‖ ≤ R)
    (hE : IntervalIntegrable E volume a b) (hj : j ∈ Icc 1 n)
    (hY : Evolves (drive P A E ζ) ε a b Y)
    (hi : i < P.cells) (ht : t ∈ Icc (P.cut i) (P.cut (i+1))) (hx : x ∈ Icc t (P.cut (i+1)))
    (F : Chart (A (P.cut i)) K) (G : Chart (A x) K) (J : Chart (A t) K) :
    vol j (G.S * Y x) ≤ exp ((∫ w in t..x, rate A E 1 j ε d (R*d) C w) + jump n K ρ H * d)
      * vol j (J.S * Y t) := by
  have hB := ha _ (hp.cut_mem hi.le)
  obtain ⟨ht',hx'⟩ := inside_cell hp hi ht hx
  have hx'' := (show x ∈ Icc a b from ⟨ht'.1.trans hx.1,hx'.2⟩)
  have hv : x ∈ Icc (P.cut i) (P.cut (i+1)) := ⟨ht.1.trans hx.1,hx.2⟩
  have hv' := mul_nonneg (mul_nonneg (Chart.cost_nonneg n hr hK.le) hH.le) hd.le
  rw [jump,mul_assoc (n:ℝ),add_mul]
  apply volume_switch hj.2 hv' hv' F.inverse J.inverse
    (switch F G hr hK hB (ha x hx'') (hs i hi x hv)).1
    (switch F J hr hK hB (ha t ht') (hs i hi t ht)).2
  have hg := interval_sub (rate_int hA hp.le hE 1 j ε d (R*d) C) ht' hx''
  apply transformed_energy (P := fun _ => F.S) hx.1 (hY.restrictIcc ht' hx')
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval hg
  filter_upwards [ae_interior] with u hu
  have hu' : u ∈ Ico (P.cut i) (P.cut (i+1)) := ⟨ht.1.trans hu.1.le,hu.2.trans_le hx.2⟩
  refine ⟨0,hasDerivAt_const _ _,F.inverse,?_⟩
  rw [zero_mul,zero_add,drive_on hp hi A E ζ hu']
  refine drive_inner he hj.2 (near F hK hH hd hR hz (hs i hi u (Ico_subset_Icc_self hu'))
    hj.2 hc) ?_ _
  simp only [Nat.sub_self,pow_zero,div_one]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul F.norm_bound F.bound (norm_nonneg _)
    (matrixCost_pos _).le) (compoundCost_pos n).le).trans hc'

theorem uniform [NeZero n] (W : Bounds n 1 M ρ)
    (hp : P.onInterval a b) (hL : b-a ≤ L) (hA : ContinuousOn A (Icc a b))
    (ha : ∀ u ∈ Icc a b, Good 1 M ρ (A u)) (hs : size P A (H*d))
    (hr : 0 < ρ) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < d)
    (hcount : (P.cells:ℝ) ≤ 1+L/ε) :
    estimate P A 1 a b ε d (expense n (cost n (invCost n*W.maxSize) ρ H L) L) := by
  classical
  let K := invCost n * W.maxSize
  have hK := show 0 < K from mul_pos (invCost_pos n) W.size_pos
  have hj := mul_nonneg (Chart.cost_nonneg n hr hK.le) hH.le
  have hj' : 0 ≤ jump n K ρ H := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hj hj)
  obtain ⟨hc,h1,h2,h3,h4,h5⟩ := cost_spec (n := n) (K := K) (H := H) (ρ := ρ) (L := L)
  have hp' : (P.cells : ℝ) ≤ (1+L)/ε :=
    hcount.trans (by rw [add_div]; exact add_le_add_left ((one_le_div he).mpr he') _)
  have ht : P.cells * (jump n K ρ H*d) ≤ cost n K ρ H L * d/ε := by
    apply (mul_le_mul_of_nonneg_right hp' (mul_nonneg hj' hd.le)).trans
    rw [div_mul_eq_mul_div,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd.le) he.le
  apply assemble hp hL hA he hd hc (mul_nonneg hj' hd.le) ht
  intro R hR
  let F := fun y hy => Classical.choice (chart_exists W (ha y hy))
  let T : Path n := fun y => if h : y ∈ Icc a b then (F y h).S else 1
  have heq : ∀ y (h : y ∈ Icc a b), T y = (F y h).S := fun y h => dite_eq_left h
  refine ⟨T,?_,?_⟩
  · intro y hy
    rw [heq y hy]
    simp only [Nat.sub_self,pow_zero,div_one]
    exact ⟨(F y hy).inverse,(F y hy).bound.trans h2,(F y hy).norm_bound.trans h3⟩
  intro ζ hz E hE j hj Y hY i hi t ht x hx
  obtain ⟨ht',hx'⟩ := inside_cell hp hi ht hx
  have hx'' : x ∈ Icc a b := ⟨ht'.1.trans hx.1,hx'.2⟩
  rw [heq t ht',heq x hx'']
  exact cell hp hA ha hs hr hK hH he hd hR h4 h5 hz hE hj hY hi ht hx
    (F _ (hp.cut_mem hi.le)) _ _

end Simple
end Crossing
