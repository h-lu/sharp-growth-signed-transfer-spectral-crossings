module

public import Proofs.RescaledFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

namespace BlockFlows
open Real
variable {E V : Path n}

variable {z R : ℝ}

def ratioNorm (G : Groups n) (B : Path n) (ε : ℝ) (i j : ℕ) (x t : ℝ) :=
  ‖block G (U B ε x t) i‖ * ‖block G (U B ε t x) j‖

theorem ratio_product (hA : ContinuousOn A (Icc c b))
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (ht : t ∈ Icc c b) (hp : p ∈ Icc c b) (hx : x ∈ Icc c b) (ε : ℝ) (i j : ℕ) :
    ratioNorm G A ε i j x t ≤ ratioNorm G A ε i j x p * ratioNorm G A ε i j p t := by
  have hf := Groups.diag_U hA hd hp hx ε
  have hg := Groups.diag_U hA hd hp ht ε
  unfold ratioNorm
  rw [← product_flow hA ht hp hx ε,← product_flow hA hx hp ht ε,
    Groups.block_mul hf,Groups.block_mul hg,mul_mul_mul_comm (‖_‖) (‖_‖) (‖_‖) (‖_‖)]
  exact mul_le_mul (norm_mul_le _ _) ((norm_mul_le _ _).trans_eq (mul_comm _ _))
    (norm_nonneg _) (by positivity)

theorem ratio_self (hG : G.valid) (hi : i < G.count) (hj : j < G.count) (A : Path n) (ε t : ℝ) :
    ratioNorm G A ε i j t t = 1 := by
  let _ : Nonempty (G.part i) := hG.nonempty hi
  let _ : Nonempty (G.part j) := hG.nonempty hj
  simp [ratioNorm,block,U_aa]

theorem short_blocks (ha : separated G A a c b M L g) (hp : spectralFrame G A P c b F)
    (he : ContinuousOn E (Icc c b)) (hb : ∀ y ∈ Icc c b, ‖E y‖ ≤ K*ε)
    (hdiag : ∀ y ∈ Icc c b, G.diag (E y) = E y) (hK : 0 ≤ K)
    (hε : 0 < ε) (hδ : positiveTime δ) (hs : ε ≤ δ^2)
    (hu : uniform n (baseCost |M| |F|) 1 1 (baseCost |M| |F|+K) C δ)
    (hC : 0 < C) (hz : z ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Icc c b) (hx : t+ε/δ*z ≤ b) (hi : i < G.count) :
    let B := conjugated A P + E
    ‖block G (U B ε (t+ε/δ*z) t) i‖ ≤
      exp ((z*alpha (A t) (G.before i).card+C*scale n 1 δ)/δ) ∧
    ‖block G (U B ε t (t+ε/δ*z)) i‖ ≤
      exp ((-z*alpha (A t) (G.q i-1)+C*scale n 1 δ)/δ) := by
  let I := G.part i
  let W := fun y => takeMat I (E y)
  let B := fun y => takeMat I (conjugated A P y)
  have hm : I.card ∈ Icc 1 n := ⟨ha.groups.size_pos hi,G.size_le i⟩
  let _ : Nonempty I := ha.groups.nonempty hi
  let _ : NeZero I.card := ⟨(ha.groups.size_pos hi).ne'⟩
  have hw : ContinuousOn W (Icc c b) := (takeMat I).continuous.comp_continuousOn he
  have hw' : ∀ y ∈ Icc c b, ‖W y‖ ≤ K*ε :=
    fun y hy => (takeMat_le _).trans (hb y hy)
  have h := short_pair (hu _ hm _ hm) ((frame_reg ha hp).take I) hw hw'
    (baseCost_pos M F) hK ha.cb hε hδ hs hz ht hx
  have hT := hδ.1
  have hZ := hz.1
  have hx' : t+ε/δ*z ∈ Icc c b := ⟨ht.1.trans (le_add_of_nonneg_right (by positivity)),hx⟩
  have hg (y) (hy : y ∈ Icc c b) :
      G.diag ((conjugated A P + E) y) = (conjugated A P + E) y := by
    rw [Pi.add_apply,Groups.diag_add,hp.diagonal hy,hdiag y hy]
  have hf (u) (hu : u ∈ Icc c b) (w) (hw : w ∈ Icc c b) :
      ‖block G (U (conjugated A P + E) ε u w) i‖ = ‖U (B+W) ε u w‖ := by
    have hw' : (fun y => takeMat I ((conjugated A P + E) y)) = B+W := by
      funext y;simp [B,W]
    rw [block,← norm_takeMat,Groups.take_U ((frame_reg ha hp).continuous.add he) hg hw hu,hw']
  have h1 : alpha (B t) 0 = alpha (A t) (G.before i).card := by
    simpa [B,I] using hp.alpha hi ht (ha.groups.size_pos hi)
  have h2 : alpha (B t) (I.card-1) = alpha (A t) (G.q i-1) := by
    have h' := hp.alpha hi ht (Nat.sub_lt (ha.groups.size_pos hi) Nat.one_pos)
    rw [Groups.q_eq,Nat.add_sub_assoc (ha.groups.size_pos hi)]
    exact h'
  have hl := mul_le_mul_of_nonneg_left (order_scale hm.1 hm.2 hδ) hC.le
  dsimp only
  rw [hf _ hx' _ ht,hf _ ht _ hx',← h1,← h2]
  exact ⟨h.1.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add le_rfl hl) hT.le)),
    h.2.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add le_rfl hl) hT.le))⟩

theorem spectral_gap (ha : separated G A a c b M L g) (ht : t ∈ Icc c b)
    (hi : i < G.count) (hj : j < i) :
    g ≤ alpha (A t) (G.q j-1) - alpha (A t) (G.before i).card := by
  have hl : j < G.last := hj.trans_le (Nat.le_sub_one_of_lt hi)
  exact (ha.gap_le ht hl).trans (sub_le_sub le_rfl
    (alpha_anti _ (ha.groups.q_lt hl) (ha.groups.high_lt hi) (Groups.valid.between G hj)))

end BlockFlows
end Crossing
