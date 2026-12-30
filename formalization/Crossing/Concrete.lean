module

public import Crossing.Limits
public import Crossing.Examples

/-! The explicit examples in §7.5, with exact limits over continuous parameters. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing.Examples
variable {n k : ℕ}

def chain (n : ℕ) : RMat n :=
  Matrix.of fun i j => if Nat.dist i.val j.val = 1 then 1 else 0

def rotatingDrift (G : Groups n) (γ : ℕ → ℝ) : RMat n :=
  Matrix.diagonal (fun i => γ (G.group i)) +
    (rotationUnit n (G.before G.last).card).map Complex.re

def concrete (G : Groups n) (γ : ℕ → ℝ) (ξ : Fin k → ℝ) (σ : ℝ) : Passage n k :=
  ⟨G, rotatingDrift G γ, γ, chain n, ξ, σ⟩

def threeBlocks : Groups 4 :=
  ⟨3, fun i => min i.val 2⟩

def fourBlocks : Groups 9 :=
  ⟨4, fun i => if i.val = 0 then 0 else if i.val < 3 then 1 else if i.val = 3 then 2 else 3⟩

def descending (l i : ℕ) : ℝ := (l : ℝ) - (i : ℝ)

def fourPassage (ξ σ : ℝ) : Passage 9 2 :=
  concrete fourBlocks (descending 4) ![0, ξ] σ

def preparedCurve (L : ℝ) : ℝ := min (1/4 + L/2) (min (1/3 + L/3) (min (1/2 + L/6) 1))
def fixedCurve (L : ℝ) : ℝ := min (1/4 + L/2) 1
def preparedLoss (L : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then L else if i = 1 then L/2 else if i = 2 then L/6 else 0

def fourPrepared (P : Passage 9 2) (b L : ℝ) : Prop :=
  ∃ (v : ℝ → Vec 9) (x : ℝ → ℝ),
    (∀ᶠ l in atTop, realVec (v l) ∧ supported P.E (v l) ∧ ‖v l‖ = 1 ∧ P.hitAt l b (v l) (x l)) ∧
    (∀ i < 4, Tendsto (fun l => P.losses l (v l) i) atTop (𝓝 (preparedLoss L i : EReal))) ∧
    Tendsto (fun l => x l ^ 2) atTop (𝓝 (preparedCurve L))

def fourFixed (P : Passage 9 2) (b L η : ℝ) : Prop :=
  let l := fun j : ℕ =>
    let t := Passage.resonant 1 j
    t + η * Real.exp (-t*L)
  (∀ i < 4, Tendsto (fun j => P.losses (l j) P.w i) atTop
    (𝓝 (if i < 3 then (L : EReal) else 0))) ∧
  ∃ x : ℕ → ℝ, (∀ᶠ j in atTop, P.hitAt (l j) b P.w (x j)) ∧
    Tendsto (fun j => x j ^ 2) atTop (𝓝 (fixedCurve L))

def intervalExample (P : Passage n k) (b a h : ℝ) : Prop :=
  P.limitSet b (fun v => v = P.w) = Icc a h ∧ P.fixedInput 1 ∧
  (∀ ε, positiveTime ε → generates (P.A ε)) ∧
  (∃ δ > (0 : ℝ), positiveMinors P.connector δ)

/-- The fixed polynomial and the short-pulse family appearing in §4.1. -/
def polynomialPath (m : ℕ) (K x : ℝ) : Mat m :=
  let P := (1 : Mat m) - (x+1) • closing m
  (K*x) • (1 : Mat m) + P * jordan m * P⁻¹

def pulsePath (m : ℕ) (s K : ℝ) (u : ℝ → ℝ) (ε x : ℝ) : Mat m :=
  let d := scale m s ε
  (K*x) • (1 : Mat m) + jordan m + (d^m * u ((x+1)/(ε/d))) • closing m

def sharpWitness (m : ℕ) (s K γ α : ℝ) (F : ℝ → Path m) : Prop :=
  ∃ M c C : ℝ, 0 < M ∧ 0 < c ∧ 0 < C ∧ 0 ≤ α ∧ α < γ ∧
    nearZero fun ε =>
      admissible m s M (5/2) 1 (-1) (3/2) (F ε) ∧
      (∀ x ∈ Icc (-1 : ℝ) (3/2), realMat (F ε x)) ∧ irreducible (F ε) (-1) (3/2) ∧
      (∀ j ∈ Ico 1 m, sharp (F ε) ε c (scale m s ε) j 1 (-1)) ∧
      advance (F ε) ε K γ α C (scale m s ε)

end Crossing.Examples
