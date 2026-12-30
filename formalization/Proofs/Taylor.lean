module

public import Proofs.Distance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Cluster
open Adapt Metric
variable {n m k : ℕ} {B X Y : Mat n} {S : Finset (Fin n)} {u : Fin n → ℂ} {z : ℂ}
  {M ρ L K δ η d : ℝ}

def slope (B : Mat n) (z : ℂ) := fderiv ℂ detAt (B,z)

def TaylorBound (n : ℕ) (M L : ℝ) : Prop :=
  ∀ p q r : Mat n × ℂ, ‖p‖ ≤ M → ‖q‖ ≤ M → ‖r‖ ≤ M →
    ‖detAt q - detAt p - fderiv ℂ detAt r (q-p)‖ ≤ L*(‖q-p‖ + ‖p-r‖)*‖q-p‖

theorem taylor_bound (n : ℕ) (M : ℝ) : ∃ L > (0:ℝ), TaylorBound n M L := by
  have hf := detAt_smooth n
  have hg : ContDiff ℂ 1 (fderiv ℂ (detAt (n := n))) := hf.fderiv_right le_top
  obtain ⟨L,hL,h⟩ := lipschitz M (hg.restrict_scalars ℝ)
  refine ⟨L,hL,fun p q r hp hq hr => ?_⟩
  apply (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    _ (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  intro z hz
  have hs := (convex_closedBall 0 M).segment_subset
    (show p ∈ closedBall 0 M by simpa [mem_closedBall] using hp)
    (show q ∈ closedBall 0 M by simpa [mem_closedBall] using hq) hz
  have ht := segment_subset_closedBall_left p q hz
  rw [mem_closedBall,dist_zero_right] at hs
  rw [mem_closedBall,dist_comm p q,dist_eq_norm,dist_eq_norm] at ht
  exact (h z r hs hr).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub _ p _).trans (add_le_add_left ht _)) hL.le)

theorem vertical (B : Mat n) (z w : ℂ) :
    slope B z (0,w) = w * jet detAt 1 (B,z) := by
  have he := (partial_z ((detAt_smooth n).of_le le_top) B z).deriv
  rw [show (0,w) = w • ((0:Mat n),(1:ℂ)) by simp, map_smul,smul_eq_mul,jet,iteratedDeriv_one]
  exact congrArg (w * ·) he.symm

def Controlled (M L : ℝ) (c : Mat n → ℂ) :=
  (∀ B : Mat n, ‖B‖ ≤ M → ‖c B‖ ≤ L) ∧
  ∀ B X : Mat n, ‖B‖ ≤ M → ‖X‖ ≤ M → ‖c X-c B‖ ≤ L*‖X-B‖

theorem control (M : ℝ) {c : Mat n → ℂ} (hc : ContDiff ℝ 2 c) :
    ∃ L : ℝ, Controlled M L c := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Mat n) M).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  obtain ⟨L,_,h⟩ := lipschitz M (hc.of_le (by norm_num))
  exact ⟨max C L,fun B hB => (hC _ (by simpa [mem_closedBall] using hB)).trans
    (le_max_left _ _),fun B X hB hX => (h X B hX hB).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _))⟩

theorem common_control (M : ℝ) (T : Finset (Mat n → ℂ)) (h : ∀ c ∈ T, ContDiff ℝ 2 c) :
    ∃ L ≥ (1:ℝ), ∀ c ∈ T, Controlled M L c := by
  choose L hL using fun c : ↥T => control M (h c c.property)
  obtain ⟨K,hK,hK'⟩ := finite_upper Finset.univ L
  refine ⟨K,hK,?_⟩
  intro c hc
  have he := hK' ⟨c,hc⟩ (Finset.mem_univ _)
  exact ⟨fun B hb => ((hL ⟨c,hc⟩).1 B hb).trans he,
    fun B X hb hx => ((hL ⟨c,hc⟩).2 B X hb hx).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩


variable {c : Mat n → ℂ} {C J H τ : ℝ}

def firstCost (C J K L : ℝ) := C + L*(J+K)*J + J*K

theorem slope_bound (ht : TaylorBound n (max M J) L) (hl : 0 < L) (hj : 1 ≤ J)
    (hc : Controlled M J c) (hB : ‖B‖ ≤ M) (hX : ‖X‖ ≤ M) (hz : ‖z‖ ≤ M)
    (hd : τ ≤ δ) (hxb : ‖X-B‖ ≤ τ)
    (hw : ‖scalar c X - scalar c B‖ ≤ C*τ*δ)
    (h1 : ‖z-c B‖ ≤ K*δ) (h2 : ‖jet detAt 1 (B,z)‖ ≤ K*δ) :
    ‖slope B z (X-B,0)‖ ≤ firstCost C J K L * τ * δ := by
  let p := (B,c B)
  let q := (X,c X)
  let r := (B,z)
  have hτ := (norm_nonneg _).trans hxb
  have hp : ‖p‖ ≤ max M J := max_le_max hB (hc.1 B hB)
  have hq : ‖q‖ ≤ max M J := max_le_max hX (hc.1 X hX)
  have hr : ‖r‖ ≤ max M J := (max_le hB hz).trans (le_max_left _ _)
  have hcx := (hc.2 B X hB hX).trans (mul_le_mul_of_nonneg_left hxb (zero_le_one.trans hj))
  have hqp : ‖q-p‖ ≤ J*τ := max_le (hxb.trans (le_mul_of_one_le_left hτ hj)) hcx
  have hpr : ‖p-r‖ ≤ K*δ := by
    simp only [p,r,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _)]
    rwa [norm_sub_rev]
  have hsum : ‖q-p‖ + ‖p-r‖ ≤ (J+K)*δ := by
    rw [add_mul]
    exact add_le_add (hqp.trans (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hj))) hpr
  have hb := (ht p q r hp hq hr).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hsum hl.le) hqp (norm_nonneg _)
      (mul_nonneg hl.le ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum)))
  have hv : ‖slope B z (0,c X-c B)‖ ≤ J*τ*(K*δ) := by
    rw [vertical,norm_mul]
    exact mul_le_mul hcx h2 (norm_nonneg _) ((norm_nonneg _).trans hcx)
  have ha : ‖slope B z (q-p)‖ ≤ C*τ*δ + L*((J+K)*δ)*(J*τ) := by
    apply (norm_le_norm_sub_add _ (detAt q - detAt p)).trans
    rw [norm_sub_rev,add_comm (C*τ*δ)]
    exact add_le_add hb hw
  have he : (X-B,(0:ℂ)) = q-p-(0,c X-c B) := by ext <;> simp [p,q]
  rw [he,map_sub]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ha hv).trans_eq
  unfold firstCost
  ring


theorem det_change {ζ : ℂ} (ht : TaylorBound n M L) (hl : 0 < L)
    (hB : ‖B‖ ≤ M) (hY : ‖B + ζ • (X-B)‖ ≤ M) (hz : ‖z‖ ≤ M)
    (hΔ : ‖ζ‖ * ‖X-B‖ ≤ τ) (hd : τ ≤ δ)
    (hw : ‖ζ‖*‖slope B z (X-B,0)‖ ≤ C*τ*δ) :
    ‖detAt (B + ζ • (X-B),z)‖ ≤ ‖detAt (B,z)‖ + (C+L)*τ*δ := by
  let p := (B,z)
  let q := (B + ζ • (X-B),z)
  have hp : ‖p‖ ≤ M := max_le hB hz
  have hq : ‖q‖ ≤ M := max_le hY hz
  have he : q-p = ζ • (X-B,(0:ℂ)) := by ext <;> simp [p,q]
  have hx : ‖q-p‖ ≤ τ := by
    rw [he,norm_smul]
    simpa [Prod.norm_def] using hΔ
  have hτ := (norm_nonneg _).trans hx
  have h0 := ht p q p hp hq hp
  rw [sub_self,norm_zero,add_zero] at h0
  have h1 : ‖slope B z (q-p)‖ ≤ C*τ*δ := by
    rw [he,map_smul,norm_smul]; exact hw
  apply (norm_le_norm_sub_add _ (detAt p)).trans
  rw [add_comm ‖detAt _‖]
  apply add_le_add_left
  apply (norm_le_norm_sub_add _ (slope B z (q-p))).trans
  apply (add_le_add h0 h1).trans
  apply (add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left hx hl.le)
    (hx.trans hd) (norm_nonneg _) (mul_nonneg hl.le hτ)) _).trans_eq
  ring

end Cluster
end Crossing
