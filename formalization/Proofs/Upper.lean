module

public import Proofs.AllGrids

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

theorem growthUpper (n m : ℕ) (s M L ρ : ℝ) (h : parameters n m s M L ρ) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        fundamental A ε a b ∧ upper A ε a b C (scale m s ε) ∧
        perturbed A m ε a b C (scale m s ε) ∧ topDegree A ε a b := by
  exact (all_grids h).upper h

theorem diskAndTruncation (n m : ℕ) (s M L ρ : ℝ) (h : parameters n m s M L ρ) :
    ∃ (C c₀ : ℝ) (P : ℝ → ℝ → ℝ → Path n → Mesh), 0 < C ∧ 0 < c₀ ∧
      (nearZero fun ε => ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        let d := scale m s ε
        let mesh := P ε a b A
        mesh.onInterval a b ∧ mesh.budget m L C d ε ∧ 2 ≤ c₀/d ∧
        diskBounds mesh A m ε a b C c₀ d) ∧
      ∀ K > (0 : ℝ), ∃ Cₖ > (0 : ℝ), nearZero fun ε =>
        ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
          degreesBound (P ε a b A) A ε a b K Cₖ (scale m s ε) := by
  exact (all_grids h).disk h

theorem levelFromExpansion (n m : ℕ) (s M L ρ K : ℝ)
    (h : parameters n m s M L ρ) (hK : 0 < K) :
    ∃ (C Cₖ c₀ : ℝ), 0 < C ∧ 0 < Cₖ ∧ 0 < c₀ ∧ nearZero fun ε =>
      ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        ∃ P : Mesh, P.onInterval a b ∧ P.budget m L C (scale m s ε) ε ∧
          diskBounds P A m ε a b C c₀ (scale m s ε) ∧
          degreesBound P A ε a b K Cₖ (scale m s ε) ∧ degreeHit P A ε a b K M Cₖ := by
  obtain ⟨C,c₀,P,hC,hc,hp,hb⟩ := diskAndTruncation n m s M L ρ h
  obtain ⟨D,hD,hd⟩ := hb K hK
  refine ⟨C,D,c₀,hC,hD,hc,?_⟩
  unfold nearZero
  filter_upwards [hp,hd,near_exp_half hK,near_pos] with ε hp' hd' ht he
  intro a b A ha
  obtain ⟨h1,h2,-,h3⟩ := hp' a b A ha
  have h4 := hd' a b A ha
  exact ⟨P ε a b A,h1,h2,h3,h4,degree_hit_of_bound h ha he ht h4⟩

theorem vector_loss_eq {n : ℕ} {A : Path n} {ε x t : ℝ} {v : Vec n}
    (he : 0 < ε) (hr : 0 < radius A ε t v x) :
    level A ε t v x = S A 1 x t - vectorLoss A ε x t v := by
  unfold radius at hr
  rw [vectorLoss,normalized,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' hr.ne',Real.log_exp,level,radius]
  field_simp
  ring

theorem level_le_growth {n : ℕ} {A : Path n} {ε x t : ℝ} {v : Vec n}
    (he : 0 < ε) (hr : 0 < radius A ε t v x) (hv : ‖v‖ = 1) :
    level A ε t v x ≤ growth A ε 1 x t := by
  rw [level,growth,vol_first]
  apply mul_le_mul_of_nonneg_left (Real.log_le_log hr _) he.le
  simpa only [radius,hv,mul_one] using norm_act_le (U A ε x t) v

namespace Support

theorem signedLoss (n m : ℕ) (s M L ρ : ℝ) (h : parameters n m s M L ρ) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
    ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
      intervalPairs a b fun x t => ∀ v : Vec n, ‖v‖ = 1 →
        level A ε t v x = S A 1 x t - vectorLoss A ε x t v ∧
        -C*scale m s ε ≤ vectorLoss A ε x t v := by
  obtain ⟨C,hC,hg⟩ := growthUpper n m s M L ρ h
  refine ⟨C,hC,?_⟩
  unfold nearZero
  filter_upwards [hg,near_pos] with ε hg' he
  intro a b A ha t ht x hx v hv
  have h0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero : ‖v‖ ≠ 0)
  have hr := radius_pos ha.1 ha.int ht ⟨ht.1.trans hx.1,hx.2⟩ h0 ε
  have hu := (hg' a b A ha).2.1 1 ⟨le_rfl,h.pos⟩ t ht x hx
  have hh := (level_le_growth he hr hv).trans hu
  have heq := vector_loss_eq he hr
  exact ⟨heq,by linarith⟩

end Support
end Crossing
