module

public import Proofs.Prediction

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

theorem near_linear (C : ℝ) (hs : 0 < s) : nearZero fun ε => C*ε ≤ s := by
  have ht : Tendsto (fun ε => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using eps_tends.const_mul C
  exact ht.eventually (ge_mem_nhds hs)

theorem terminal_predictions (n : ℕ) (M L g F H₀ C₀ M₂ δ : ℝ) :
    ∃ D > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
      ∀ W, T.majorizes W → ∀ p ∈ Icc T.c T.b,
        (T.Q .largest W p ≤ C₀*ε ∨ T.Q .selected W p ≤ C₀*ε) →
        T.predicts T.Y p D ∧
        (simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
          T.predicts T.phaseY p D) := by
  obtain ⟨K,μ,s,hk,hm,hs,hr⟩ := terminalRecovery n M L g F H₀
  obtain ⟨B,r,hb,ht,hq⟩ := (pairQuadrature n M L g M₂ δ).2 F H₀
  let D := max K B * (1+K * |C₀|)
  refine ⟨D,by unfold D;positivity,?_⟩
  unfold nearZero
  filter_upwards [hr,hq,near_pos,near_linear C₀ (lt_min hs ht)] with ε hu hv he hi
  intro T hT h W hw p hp hh
  subst ε
  obtain ⟨o,ho⟩ : ∃ o, T.Q o W p ≤ C₀*T.ε :=
    hh.elim (fun h => ⟨.largest,h⟩) (fun h => ⟨.selected,h⟩)
  have hR := (hu _ rfl h).2.2 W hw
  have h₁ : T.pass o W s := .inr ⟨_,hp,ho.trans (hi.trans (min_le_left ..))⟩
  have h₂ : T.pass o W r := .inr ⟨_,hp,ho.trans (hi.trans (min_le_right ..))⟩
  have aux {Y : Path n} {A : ℝ} (ha : A ≤ max K B)
      (hr : ∀ x ∈ Icc T.c T.b, recoveryAt (T.Ux x) (Y x) T.ε A (T.Q o W x)) :
      T.predicts Y p D := by
    intro x hx
    have hx' : x ∈ Icc T.c T.b := ⟨hp.1.trans hx.1,hx.2⟩
    have hq' := (h.Q_after he hk hm (hR.2 o).1 hp hx).trans
      (mul_le_mul_of_nonneg_left (ho.trans (mul_le_mul_of_nonneg_right (le_abs_self _) he.le)) hk.le)
    have hd := hr _ hx'
    refine ⟨hd.1,hd.2.1.mono ?_⟩
    rw [show D*T.ε = max K B * (T.ε + K * (|C₀| * T.ε)) by unfold D;ring]
    exact mul_le_mul ha (add_le_add_right hq' _) (add_pos he (h.Qpos o W hx')).le
      (hk.le.trans (le_max_left ..))
  exact ⟨aux (le_max_left ..) (fun x hx => ((hR.2 o).2.1 h₁ _ hx).1),
    fun hs' hf => aux (le_max_right ..) ((hv _ rfl h hs' hf _ hw).1 _ h₂)⟩

open Terminal in
theorem exactRowReturn (n : ℕ) (M L g F H₀ C₀ M₂ δ κ K : ℝ) (hk : 0 < κ) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
      ∀ W, T.majorizes W → ∀ p ∈ Icc T.c T.b,
        (T.Q .largest W p ≤ C₀*ε ∨ T.Q .selected W p ≤ C₀*ε) →
        (∀ x ∈ Icc p T.b, ∀ v : Vec n, v ≠ 0 →
          |ε * Real.log (‖act (T.Ux x) v‖ / ‖act (T.Y x) v‖)| ≤ C*ε^2) ∧
        T.predictedReturn T.Y p κ K C ∧
        (simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
          T.predictedReturn T.phaseY p κ K C) := by
  obtain ⟨D,hd,hh⟩ := terminal_predictions n M L g F H₀ C₀ M₂ δ
  have hc := returnCost_ge D M κ K
  refine ⟨returnCost D M κ K,hd.trans_le hc,?_⟩
  unfold nearZero
  filter_upwards [hh,near_pos] with ε hr he
  intro T ht h W hw p hp hq
  obtain ⟨h₁,h₂⟩ := hr T ht h W hw p hp hq
  subst ε
  exact ⟨fun x hx v hv => (h.predicted_log he hd hp h₁ hx hv).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),h.true_return he hd hp h₁ le_rfl hk,
    fun hs hf => h.true_return he hd hp (h₂ hs hf) le_rfl hk⟩

end Crossing

