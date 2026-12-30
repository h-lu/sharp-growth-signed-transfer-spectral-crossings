module

public import Proofs.RecoverPhase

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

open Terminal.data

theorem pairQuadrature (n : ℕ) (M L g M₂ δ : ℝ) :
    (∃ F > (0 : ℝ), ∀ (G : Groups n) (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → simplePairs G A c b M₂ δ →
        ∃ P, eigenFrame G A P c b F) ∧
    ∀ F H₀ : ℝ, ∃ (C cₛ : ℝ), 0 < C ∧ 0 < cₛ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
        ∀ W : ℕ → ℝ, T.majorizes W → T.quadrature W C cₛ := by
  refine ⟨pairFrames n M L g M₂ δ,?_⟩
  intro F H₀
  by_cases hd : 0 < δ
  · obtain ⟨K,μ,s,hk,hm,hc,ht⟩ := terminalRecovery n M L g F H₀
    obtain ⟨D,_,hu⟩ := terminalBounds n M L F H₀ (by positivity : 0 < δ/3)
    let a := 2*K + phaseAmplify n M L F H₀ δ D
    let b := (n+1:ℝ) + (rowCost F K s + groupCost n D)
    let d := (n:ℝ) * (2*rowCost F K s + groupCost n D)
    let C := max a (max b d)
    have ha : a ≤ C := le_max_left ..
    have hb : b ≤ C := le_max_of_le_right (le_max_left ..)
    have hd' : d ≤ C := le_max_of_le_right (le_max_right ..)
    have hp : 0 < a := add_pos_of_pos_of_nonneg (by positivity) (phaseAmplify_nn _ _ _ _ _ _ hd)
    refine ⟨C,s,hp.trans_le ha,hc,?_⟩
    unfold nearZero
    filter_upwards [ht,hu,small_constant H₀,small_constant (phaseErr n M L F H₀ δ D),
      small_constant (phaseAmplify n M L F H₀ δ D)] with ε hr hu' h₀ h₁ h₂
    intro T he h hs hP W hw
    subst ε
    have hv := hr T rfl h
    have hR := hv.2.2 W hw
    have hB := h.bands_fine hu'.1 hs hu'.2
    refine ⟨fun _ hh _ hx => h.phase_recovery hu'.1 h₀ hv.2.1 hk hR hx hh hs hP hB h₁ h₂ ha,?_⟩
    intro p hP' hh x hx
    obtain ⟨o,hq⟩ : ∃ o, T.Q o W p ≤ s := hh.elim
      (fun h' => ⟨.largest,h'⟩) (fun h' => ⟨.selected,h'⟩)
    exact ⟨fun _ hv' => h.max_law hu'.1 h₀ hv.2.1 hk hm hR hP' hq hx hs hB hb hv',
      fun _ hj => h.partial_growth hu'.1 h₀ hv.2.1 hk hm hc hR hP' hq hx hs hB hd' hj.2⟩
  exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ _ _ hs => (hd hs.1).elim⟩

end Crossing

