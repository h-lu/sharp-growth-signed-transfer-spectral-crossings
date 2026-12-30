module

public import Proofs.GreenBall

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

variable {D : Path n}

def source (G : Groups n) (D Y : Path n) : Path n := fun y => nonlinear G (D y) (Y y)

theorem source_cont (hD : ContinuousOn D (Icc c b)) (hY : ContinuousOn Y (Icc c b)) (G : Groups n) :
    ContinuousOn (source G D Y) (Icc c b) := by
  have hw : ContinuousOn (fun x => D x * (1+Y x)) (Icc c b) :=
    hD.mul (continuousOn_const.add hY)
  exact hw.neg.add (hY.mul (G.diagCLM.continuous.comp_continuousOn hw))

def liftCost (n : ℕ) (C M μ : ℝ) := matrixCost n * (C*cost n M)/μ

theorem lift_pos (n : ℕ) (hC : 0 < C) (hM : 0 ≤ M) (hm : 0 < μ) : 0 < liftCost n C M μ :=
  div_pos (mul_pos (matrixCost_pos n) (mul_pos hC (cost_pos _ hM))) hm

theorem point (hG : G.valid) (ha : ContinuousOn A (Icc c b)) (hcb : c < b)
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (hD : ContinuousOn D (Icc c b)) (hB : ∀ y ∈ Icc c b, ‖D y‖ ≤ M)
    (hC : 0 < C) (hm : 0 < μ) (he : 0 < ε)
    (h : decay G A c b ε C μ) (hs : liftCost n C M μ * ε ≤ 1/2) :
    ∃ Y : Path n, ball n c b Y ∧ EqOn Y (solve G A c b ε (source G D Y)) (Icc c b) ∧
      ∀ x ∈ Icc c b, ‖Y x‖ ≤ liftCost n C M μ * ε := by
  let _ : NeZero n := ⟨hG.dim_pos.ne'⟩
  let Φ := fun Y => solve G A c b ε (source G D Y)
  have hM := (norm_nonneg _).trans (hB _ (left_mem_Icc.mpr hcb.le))
  have hb (Y : Path n) (hy : ball n c b Y) (x : ℝ) (hx : x ∈ Icc c b) :
      ‖Φ Y x‖ ≤ liftCost n C M μ * ε := by
    refine (bound hG ha hd (source_cont hD hy.1 _) (fun _ hu =>
      force_bound (hB _ hu) (hy.2 _ hu) _) hC hm he h hx).trans_eq ?_
    unfold liftCost;ring
  have hb' (Y : Path n) (hy : ball n c b Y) : ball n c b (Φ Y) :=
    ⟨(smooth ha (source_cont hD hy.1 _) hcb _ _).continuousOn,
      fun _ hx => (hb _ hy _ hx).trans (hs.trans (by norm_num))⟩
  have hl (Y Z : Path n) (hy : ball n c b Y) (hz : ball n c b Z) (r : ℝ) (hr : 0 ≤ r)
      (hdist : ∀ x ∈ Icc c b, ‖Y x-Z x‖ ≤ r) (x : ℝ) (hx : x ∈ Icc c b) :
      ‖Φ Y x - Φ Z x‖ ≤ 1/2*r := by
    have hY := source_cont hD hy.1 G
    have hZ := source_cont hD hz.1 G
    have hh (u : ℝ) (hu : u ∈ Icc c b) : ‖(source G D Y - source G D Z) u‖ ≤ cost n M*r :=
      (force_lip (hB u hu) (hy.2 _ hu) (hz.2 _ hu) G).trans
        (mul_le_mul_of_nonneg_left (hdist u hu) (cost_pos n hM).le)
    unfold Φ
    rw [← sub ha hY hZ hx]
    refine (bound hG ha hd (hY.sub hZ) hh hC hm he h hx).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs hr))
    unfold liftCost;ring
  obtain ⟨Y,hy,hf⟩ := fixed_ball Φ hb' hl
  exact ⟨Y,hy,hf,fun _ hx => by rw [hf hx];exact hb _ hy _ hx⟩

def correction (G : Groups n) (A D Y : Path n) (c b ε H₀ : ℝ) : Prop :=
  ContDiffOn ℝ 1 Y (Icc c b) ∧
  (∀ i j, G.group j < G.group i → Y c i j = 0) ∧
  (∀ i j, G.group i < G.group j → Y b i j = 0) ∧
  ∀ x ∈ Icc c b, G.diag (Y x) = 0 ∧ ‖Y x‖ ≤ H₀*ε ∧
    HasDerivWithinAt Y (ε⁻¹ • (A x*Y x-Y x*A x) - G.off (D x*(1+Y x))
      + Y x * G.diag (D x*(1+Y x))) (Icc c b) x

theorem exists_correction (hG : G.valid) (ha : ContinuousOn A (Icc c b)) (hcb : c < b)
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (hD : ContinuousOn D (Icc c b)) (hB : ∀ y ∈ Icc c b, ‖D y‖ ≤ M)
    (hC : 0 < C) (hm : 0 < μ) (he : 0 < ε)
    (h : decay G A c b ε C μ) (hs : liftCost n C M μ * ε ≤ 1/2) :
    ∃ Y : Path n, correction G A D Y c b ε (liftCost n C M μ) := by
  obtain ⟨Y,hy,hf,hb⟩ := point hG ha hcb hd hD hB hC hm he h hs
  have hu := source_cont hD hy.1 G
  refine ⟨Y,(smooth ha hu hcb G ε).congr hf,?_,?_,?_⟩
  · intro i j hij
    rw [hf (left_mem_Icc.mpr hcb.le),lower_initial _ _ _ _ _ hij]
  · intro i j hij
    rw [hf (right_mem_Icc.mpr hcb.le),upper_terminal _ _ _ _ _ hij]
  intro x hx
  have hz : G.diag (Y x) = 0 := by rw [hf hx,diagonal]
  refine ⟨hz,hb x hx,?_⟩
  have heq := equation ha hu hx (hd x hx) ε
  dsimp only at heq
  rw [← hf hx,source,force_eq _ _ hz,← add_assoc,← sub_eq_add_neg] at heq
  exact heq.congr (fun _ h => hf h) (hf hx)

end Green
end Crossing
