module

public import Proofs.GreenOperator

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

namespace Green
open Real BlockFlows
variable {B Y Z : Path n} {u v : Fin n} {R : ℝ}

def ball (n : ℕ) (c b : ℝ) (Y : Path n) : Prop :=
  ContinuousOn Y (Icc c b) ∧ ∀ x ∈ Icc c b, ‖Y x‖ ≤ 1

theorem fixed_ball (Φ : Path n → Path n)
    (h : ∀ Y, ball n c b Y → ball n c b (Φ Y))
    (hl : ∀ Y Z, ball n c b Y → ball n c b Z → ∀ r ≥ (0:ℝ),
      (∀ x ∈ Icc c b, ‖Y x-Z x‖ ≤ r) →
      ∀ x ∈ Icc c b, ‖Φ Y x - Φ Z x‖ ≤ 1/2*r) :
    ∃ Y, ball n c b Y ∧ EqOn Y (Φ Y) (Icc c b) := by
  let D := Icc c b
  let S := Metric.closedBall (0 : C(↥D, Mat n)) 1
  let Y : S → Path n := fun f x => if hx : x ∈ D then f.val ⟨x,hx⟩ else 0
  have hy (f : S) (x : ℝ) (hx : x ∈ D) : Y f x = f.val ⟨x,hx⟩ := by simp [Y,hx]
  have hb (f : S) : ball n c b (Y f) := by
    constructor
    · apply continuousOn_iff_continuous_domRestrict.mpr
      have he : D.domRestrict (Y f) = f.val := by
        ext x : 1
        exact hy f x x.property
      rw [show Icc c b = D from rfl,he]
      exact f.val.continuous
    intro x hx
    rw [hy f x hx]
    exact (f.val.norm_coe_le_norm _).trans (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp f.property)
  let F : S → S := fun f =>
    ⟨⟨D.domRestrict (Φ (Y f)), continuousOn_iff_continuous_domRestrict.mp (h _ (hb f)).1⟩,by
      rw [Metric.mem_closedBall,dist_zero_right,ContinuousMap.norm_le _ zero_le_one]
      intro x
      exact (h _ (hb f)).2 x x.property⟩
  let _ : Nonempty S := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let _ : CompleteSpace S := @IsClosed.completeSpace_coe _ _ _ _ Metric.isClosed_closedBall
  have hc : ContractingWith (1/2) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    change dist (F f).val (F g).val ≤ _
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    have hr (y : ℝ) (hy' : y ∈ Icc c b) : ‖Y f y-Y g y‖ ≤ dist f g := by
      rw [hy f y hy',hy g y hy',← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) _
    rw [dist_eq_norm]
    push_cast
    exact hl _ _ (hb f) (hb g) _ dist_nonneg hr _ x.property
  let f := ContractingWith.fixedPoint F hc
  have hf : F f = f := hc.fixedPoint_isFixedPt
  refine ⟨Y f,hb f,?_⟩
  intro x hx
  rw [hy f x hx]
  exact (congrArg (fun g : S => g.val ⟨x,hx⟩) hf).symm

def nonlinear (G : Groups n) (D X : Mat n) : Mat n :=
  -(D*(1+X)) + X * G.diag (D*(1+X))

theorem diag_right {D : Mat n} (hd : G.diag D = D) (X : Mat n) :
    G.diag (X*D) = G.diag X * D := by
  ext i j
  simp only [Groups.diag,Matrix.of_apply,Matrix.mul_apply]
  split
  · rename_i he
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : G.group k = G.group j
    · rw [ite_eq_left (he.trans h.symm)]
    rw [Groups.diag_iff.mp hd _ _ h,mul_zero,mul_zero]
  rename_i he
  symm
  apply Finset.sum_eq_zero
  intro k _
  split
  · next e => rw [Groups.diag_iff.mp hd _ _ (fun h => he (e.trans h)),mul_zero]
  rw [zero_mul]

theorem force_eq (D X : Mat n) (hx : G.diag X = 0) :
    G.off (nonlinear G D X) = -G.off (D*(1+X)) + X * G.diag (D*(1+X)) := by
  have hn (Y : Mat n) : G.diag (-Y) = -G.diag Y := map_neg G.diagCLM Y
  rw [nonlinear,Groups.off,Groups.diag_add,hn,diag_right (G.diag_diag _),hx,zero_mul,
    Groups.off]
  abel

def cost (n : ℕ) (M : ℝ) := 4 * (1+matrixCost n) * (M+1)

theorem cost_pos (n : ℕ) (hM : 0 ≤ M) : 0 < cost n M := by
  have := matrixCost_pos n
  unfold cost;positivity

variable {D X W : Mat n}

theorem force_bound [NeZero n] (hD : ‖D‖ ≤ M) (hX : ‖X‖ ≤ 1) (G : Groups n) :
    ‖nonlinear G D X‖ ≤ cost n M := by
  have hM := (norm_nonneg _).trans hD
  have h := matrixCost_pos n
  have hd : ‖D*(1+X)‖ ≤ M*2 :=
    (norm_mul_le _ _).trans (mul_le_mul hD ((norm_add_le _ _).trans (by rw [norm_one];linarith))
      (norm_nonneg _) hM)
  have ht := (G.diag_le _).trans (mul_le_mul_of_nonneg_left hd h.le)
  rw [nonlinear]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hz := (norm_mul_le X (G.diag (D*(1+X)))).trans
    (mul_le_of_le_one_left (norm_nonneg _) hX)
  unfold cost
  nlinarith

theorem force_lip [NeZero n] (hD : ‖D‖ ≤ M) (hX : ‖X‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (G : Groups n) : ‖nonlinear G D X - nonlinear G D W‖ ≤ cost n M*‖X-W‖ := by
  have hM := (norm_nonneg _).trans hD
  have h := matrixCost_pos n
  have hd : ‖D*(1+X)‖ ≤ M*2 :=
    (norm_mul_le _ _).trans (mul_le_mul hD ((norm_add_le _ _).trans (by rw [norm_one];linarith))
      (norm_nonneg _) hM)
  have ht := (G.diag_le _).trans (mul_le_mul_of_nonneg_left hd h.le)
  have hy : ‖D*(X-W)‖ ≤ M*‖X-W‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hv := (G.diag_le _).trans (mul_le_mul_of_nonneg_left hy h.le)
  have he : nonlinear G D X - nonlinear G D W =
      -(D*(X-W)) + (X-W) * G.diag (D*(1+X)) + W * G.diag (D*(X-W)) := by
    have hs : D*(X-W) = D*(1+X)-D*(1+W) := by noncomm_ring
    rw [nonlinear,nonlinear,hs,Groups.diag_sub]
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_neg _).trans_le hy) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ht
      (norm_nonneg _))))) ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hW).trans hv))).trans ?_)
  rw [cost]
  have hc : M + matrixCost n*(M*2) + matrixCost n*M ≤ 4*(1+matrixCost n)*(M+1) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg (X-W))]

end Green
end Crossing
