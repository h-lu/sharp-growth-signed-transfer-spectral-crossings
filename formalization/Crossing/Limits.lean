module

public import Crossing.Cancellation
public import Crossing.Recovery

/-! Explicit parameter families for the fixed-D conclusions and terminal margins. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n k : ℕ}

/-- A prescribed uniform positive minor bound also allows ξ and B to vary.
G, D, rate order and the width are fixed. -/
def varyingData (P : ℝ → Passage n k) (G : Groups n) (D : RMat n)
    (γ : ℕ → ℝ) (M g σ δ : ℝ) : Prop :=
  ∀ᶠ l in atTop, (P l).G = G ∧ (P l).D = D ∧ (P l).γ = γ ∧ (P l).σ = σ ∧
    (P l).bounded M g ∧ positiveMinors (P l).connector δ

def varyingLosses (P : ℝ → Passage n k) (G : Groups n) (C : ℝ) : Prop :=
  let r := G.reach (G.size G.last)
  ∀ L : ℕ → EReal, decreasingLosses r L →
    ∃ v : ℝ → Vec n, (∀ᶠ l in atTop, realVec (v l) ∧ ‖v l‖ = 1 ∧
      supported (G.part G.last) (v l) ∧ realizesLosses r L ((P l).losses l (v l)) (C/l)) ∧
      ∀ i ≤ r, Tendsto (fun l => (P l).losses l (v l) i) atTop (𝓝 (L i))

def varyingReturns (P : ℝ → Passage n k) (G : Groups n) (γ : ℕ → ℝ) (b : ℝ) : Prop :=
  let r := G.reach (G.size G.last)
  let I := Icc (Real.sqrt (γ G.last/γ 0)) (Real.sqrt (γ G.last/γ r))
  (∀ z ∈ I, ∃ (v : ℝ → Vec n) (x : ℝ → ℝ), Tendsto x atTop (𝓝 z) ∧
    ∀ᶠ l in atTop, ‖v l‖ = 1 ∧ realVec (v l) ∧ supported (G.part G.last) (v l) ∧
      (P l).hitAt l b (v l) (x l)) ∧
  ∀ (v : ℕ → Vec n) (l x : ℕ → ℝ) (z c : ℝ), 0 < c → Tendsto l atTop atTop →
    Tendsto x atTop (𝓝 z) →
    (∀ᶠ i in atTop, ‖v i‖ = 1 ∧ c ≤ ‖restrictVec (v i) (G.part G.last)‖ ∧
      (P (l i)).hitAt (l i) b (v i) (x i)) → z ∈ I

def varyingCentral (D : RMat n) (ξ : Fin k → ℝ) (σ : ℝ) (B : ℝ → RMat n) : Path n :=
  fun t =>
    let u := σ^2*t^2/2
    profile ξ t • (NormedSpace.exp ((-u) • cx D) * cx (B t) * NormedSpace.exp (u • cx D))

def centralLimit (A : Path n) (Z : Mat n) : Prop :=
  Tendsto (fun w : ℝ × ℝ => U A 1 w.1 w.2) (atTop ×ˢ atBot) (𝓝 Z)

def collision (Z : Mat n) : Prop := ∃ z : ℂ, 2 ≤ (roots Z).count z

def attainedCuts (T : ℝ → Terminal n) : Prop :=
  ∀ η > (0 : ℝ), nearZero fun ε =>
    (T ε).G.cuts fun i =>
      let q := (T ε).G.q i
      |growth (T ε).A ε q (T ε).b (T ε).a - S (T ε).A q (T ε).b (T ε).a| ≤ η

def Terminal.spectralCap (T : Terminal n) (m : ℕ) (s C : ℝ) (i : ℕ) : ℝ :=
  Real.exp ((S T.A (T.G.q i) T.c T.a + C*scale m s T.ε)/T.ε)

def admissibleTerminalFamily (T : ℝ → Terminal n) (m : ℕ)
    (s M L ρ M₁ g F H₀ : ℝ) : Prop :=
  nearZero fun ε => (T ε).ε = ε ∧ (T ε).data M₁ L g F H₀ ∧
    admissible m s M L ρ (T ε).a (T ε).b (T ε).A

def modulusClass (m : ℕ) (M L ρ a b : ℝ) (ω : ℝ → ℝ) (A : Path n) : Prop :=
  a ≤ b ∧ b-a ≤ L ∧ ContinuousOn A (Icc a b) ∧
  ∀ x ∈ Icc a b, ‖A x‖ ≤ M ∧ diskCap m ρ (A x) ∧
    ∀ y ∈ Icc a b, ‖A x-A y‖ ≤ ω |x-y|

end Crossing
