module

public import Proofs.Budget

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

def defect (n : ℕ) (C : ℝ) := matrixCost n * C * (2*invCost n)
def spectral (n : ℕ) (C : ℝ) :=
  n * (matchFactor n * defect n C) + compoundCost n * defect n C
def velocity := matrixCost n * W.L * M
def motion := compoundCost n * (velocity W * (2*invCost n))
def padding := W.maxSize + matrixCost n
def perturb := compoundCost n * (padding W * (2*invCost n))

theorem defect_pos (n : ℕ) (hC : 0 < C) : 0 < defect n C := by
  have := matrixCost_pos n
  have := invCost_pos n
  unfold defect
  positivity

theorem velocity_nonneg (hM : 0 ≤ M) : 0 ≤ velocity W :=
  mul_nonneg (mul_pos (matrixCost_pos n) W.pos).le hM

theorem motion_nonneg (hM : 0 ≤ M) : 0 ≤ motion W :=
  mul_nonneg (compoundCost_pos n).le
    (mul_nonneg (velocity_nonneg W hM) (mul_pos (by norm_num) (invCost_pos _)).le)

theorem compare_scaled (hm : 1 < m) (hB : Good m M ρ B) (hX : ‖X‖ ≤ M)
    (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) (hζ : ‖ζ‖ ≤ R)
    (hx : ‖X-B‖ ≤ W.radius*d^(m-1)) (hs : Small T.T m d B X) :
    W.Close B (B + ζ • (X-B)) (R*d) ∧
      Compare B (B + ζ • (X-B)) M (R*d) (max 1 T.C) := by
  obtain ⟨hη,-,hr⟩ := Fixed.scale_facts hd hR
  have hc := scaled_norm hm hd hr hζ hx
  have hv := T.compare hB hX hd hR hζ (W.close_norm hB hη hc)
    (hx.trans (mul_le_of_le_one_left (by positivity) W.radius_le)) hs
  exact ⟨hc,fun z hz ha => (hv z hz ha).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

theorem compare_self (hm : 1 < m) (hB : Good m M ρ B) (hX : ‖X‖ ≤ M)
    (hd : 0 < d) (hR : R ∈ Icc 2 (1/d))
    (hx : ‖X-B‖ ≤ W.radius*d^(m-1)) (hs : Small T.T m d B X) :
    W.Close B X (R*d) ∧ Compare B X M (R*d) (max 1 T.C) := by
  simpa only [one_smul,add_sub_cancel] using
    (compare_scaled W T hm hB hX hd hR (ζ := 1)
      (by rw [norm_one]; exact (Fixed.scale_facts hd hR).2.2) hx hs)

theorem approx (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B V η) (hp : Compare B V M η C) (hC : 0 < C) (F : Frame B η) :
    ‖F.S V * V * (F.S V)⁻¹ - F.Z‖ ≤ defect n C * η := by
  obtain ⟨hi,hi'⟩ := W.inverse_bound hB hη F hc
  have h := F.generator_le (Y := V) hη.1 hC.le (fun i =>
    hp _ (F.D.node_bound hB.1 hη.2 i) (F.D.away i))
  apply (similar_close hi V F.Z).trans
  apply (mul_le_mul h hi' (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq
  unfold defect
  ring

theorem pair (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B V η) (hp : Compare B V M η C) (hC : 0 < C) (F : Frame B η) :
    paired F.Z V (matchFactor n * defect n C * η) := by
  rw [mul_assoc]
  exact similarity_pair (mul_pos (defect_pos n hC) hη.1)
    (W.inverse_bound hB hη F hc).1 (approx W hB hη hc hp hC F)

theorem near (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hx : W.Close B X η) (hpx : Compare B X M η C)
    (hc : W.Close B V η) (hp : Compare B V M η C) (hC : 0 < C) (F : Frame B η) (hj : j ≤ n) :
    Dissipates j (F.S V * V * (F.S V)⁻¹) (sigma j X + spectral n C * η) := by
  apply (near_diagonal (pair W hB hη hx hpx hC F) (approx W hB hη hc hp hC F) hj).mono
  have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj)
    (mul_nonneg (mul_nonneg (matchFactor_nonneg n) (defect_pos n hC).le) hη.1.le)
  unfold spectral
  linarith


theorem norm_bound (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B V η) (hd : 0 < d) (hle : d ≤ η) (F : Frame B η) :
    ‖F.S V‖ ≤ padding W / d^(m-1) := by
  have h := (W.frame_small hB hη F hc).trans
    (mul_le_of_le_one_right (matrixCost_pos _).le W.radius_mul)
  apply (norm_le_norm_sub_add _ (F.S B)).trans
  rw [padding,add_div,add_comm]
  apply add_le_add
  · exact (W.frame_bound hB hη F).trans (div_le_div_of_nonneg_left
      W.size_pos.le (by positivity) (pow_le_pow_left₀ hd.le hle _))
  · exact h.trans (le_div_self (matrixCost_pos _).le
      (pow_pos hd _) (pow_le_one₀ hd.le (hle.trans hη.2)))

theorem perturb_cost (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B V η) (hd : 0 < d) (hle : d ≤ η) (F : Frame B η) (hK : perturb W ≤ K) :
    compoundCost n * (‖F.S V‖ * ‖(F.S V)⁻¹‖) ≤ K/d^(m-1) := by
  have hn := norm_bound W hB hη hc hd hle F
  have hi := (W.inverse_bound hB hη F hc).2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hn hi (norm_nonneg _)
    ((norm_nonneg _).trans hn)) (compoundCost_pos _).le).trans
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hK (by positivity)

theorem motion_cost (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hc : W.Close B V η) (hd : 0 < d) (hle : d ≤ η) (F : Frame B η)
    (he : 0 < ε) (hed : ε ≤ d^m) (hv : ‖D‖ ≤ velocity W/d^(m-1)) :
    compoundCost n * ‖D * (F.S V)⁻¹‖ ≤ ε⁻¹ * (motion W * η) := by
  have hi := (W.inverse_bound hB hη F hc).2
  have hu := (norm_mul_le _ _).trans (mul_le_mul hv hi (norm_nonneg _) ((norm_nonneg _).trans hv))
  apply (mul_le_mul_of_nonneg_left hu (compoundCost_pos n).le).trans
  rw [div_mul_eq_mul_div,← mul_div_assoc,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) he,
    mul_assoc (motion W)]
  have he' : ε ≤ η*d^(m-1) := by
    apply hed.trans
    rw [show d^m = d*d^(m-1) by rw [← pow_succ',Nat.sub_add_cancel W.order]]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  exact mul_le_mul_of_nonneg_left he' (motion_nonneg W ((norm_nonneg _).trans hB.1))

theorem dissipates (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hx : W.Close B X η) (hpx : Compare B X M η C)
    (hc : W.Close B V η) (hp : Compare B V M η C) (hC : 0 < C)
    (hd : 0 < d) (hle : d ≤ η) (F : Frame B η)
    (he : 0 < ε) (hed : ε ≤ d^m) (hv : ‖D‖ ≤ velocity W/d^(m-1))
    (hj : j ≤ n) (hK : spectral n C + motion W ≤ K) (hK' : perturb W ≤ K)
    (N : Mat n) :
    Dissipates j (D * (F.S V)⁻¹ + ε⁻¹ • (F.S V * (V+N) * (F.S V)⁻¹))
      (ε⁻¹*(sigma j X + K*η + K/d^(m-1)*‖N‖)) := by
  have h1 := near W hB hη hx hpx hc hp hC F hj
  have h2 := perturb_cost W hB hη hc hd hle F hK'
  have h3 := motion_cost W hB hη hc hd hle F he hed hv
  have h4 := (dissipates_norm (D * (F.S V)⁻¹) hj).mono h3
  have h5 := h1.mono (show sigma j X + spectral n C * η ≤
      sigma j X - motion W * η + K * η by linarith [mul_le_mul_of_nonneg_right hK hη.1.le])
  apply (h4.add (drive_inner he hj h5 h2 N)).mono
  exact le_of_eq (by ring)

end Moving
end Crossing
