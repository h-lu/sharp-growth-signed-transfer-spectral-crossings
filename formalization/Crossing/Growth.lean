module

public import Crossing.Base

/-! Growth, interpolation and frozen transient hypotheses. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n : ℕ}

def upper (A : Path n) (ε a b C d : ℝ) : Prop :=
  degrees n fun j => intervalPairs a b fun x t =>
    growth A ε j x t ≤ S A j x t + C*d

def perturbed (A : Path n) (m : ℕ) (ε a b C d : ℝ) : Prop :=
  ∀ E : Path n, IntegrableOn E (Icc a b) →
    fundamental (A + E) ε a b ∧
    degrees n fun j => intervalPairs a b fun x t =>
      growth (A + E) ε j x t ≤ S A j x t + C*d +
        C / d^(m-1) * (∫ u in t..x, ‖E u‖)

def topDegree (A : Path n) (ε a b : ℝ) : Prop :=
  intervalPairs a b fun x t =>
    vol n (U A ε x t) = ‖(U A ε x t).det‖ ∧
    growth A ε n x t = S A n x t

def sharp (A : Path n) (ε c d : ℝ) (j : ℕ) (x t : ℝ) : Prop :=
  c*d ≤ growth A ε j x t - S A j x t

def lowerFamily (n m j : ℕ) (s : ℝ) : Prop :=
  ∃ (F : ℝ → Path n) (a b M L ρ c : ℝ),
    parameters n m s M L ρ ∧ a < b ∧ 0 < c ∧ nearZero fun ε =>
      admissible m s M L ρ a b (F ε) ∧ (∀ x ∈ Icc a b, realMat (F ε x)) ∧
      sharp (F ε) ε c (scale m s ε) j b a

def advance (A : Path n) (ε K γ u C d : ℝ) : Prop :=
  let f := level A ε (-1) (coord n 0)
  let g := fun x => S A 1 x (-1)
  (∀ x ∈ Icc (-1 : ℝ) (3/2),
    |f x - (K*(x^2-1)/2 + γ*d*(x+1))| ≤ C*ε ∧
    |g x - (K*(x^2-1)/2 + u*d*(x+1))| ≤ C*ε) ∧
  ∃ xe xa : ℝ, firstReturn A ε (-1) (3/2) (coord n 0) xe ∧
    firstZero (-1) (3/2) f xe ∧ firstZero (-1) (3/2) g xa ∧ xe < xa ∧
    |xe - (1-2*γ*d/K)| ≤ C*ε ∧ |(xa-xe) - 2*(γ-u)*d/K| ≤ C*ε

/-- Shared sharp example in 1.1 and 4.1. The path is held fixed at saturation. -/
def jointFamily (m : ℕ) (s : ℝ) : Prop :=
  ∃ (F : ℝ → Path m) (M ρ c C K γ u : ℝ),
    0 < M ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧ 0 ≤ u ∧ u < γ ∧
    (saturated m s → fixedPolynomial F (-1) (3/2)) ∧ nearZero fun ε =>
      admissible m s M (5/2) ρ (-1) (3/2) (F ε) ∧
      (∀ x ∈ Icc (-1 : ℝ) (3/2), realMat (F ε x)) ∧ irreducible (F ε) (-1) (3/2) ∧
      (∀ j ∈ Ico 1 m, sharp (F ε) ε c (scale m s ε) j 1 (-1)) ∧
      advance (F ε) ε K γ u C (scale m s ε)

/-- Cut positions outside 0,...,cells are immaterial. Zero cells cover [a,a]. -/
structure Mesh where
  cells : ℕ
  cut : ℕ → ℝ

def Mesh.onInterval (P : Mesh) (a b : ℝ) : Prop :=
  P.cut 0 = a ∧ P.cut P.cells = b ∧ ∀ i < P.cells, P.cut i < P.cut (i+1)

def Mesh.fine (P : Mesh) (δ : ℝ) : Prop :=
  ∀ i < P.cells, P.cut (i+1) - P.cut i ≤ δ

def Mesh.budget (P : Mesh) (m : ℕ) (L C d ε : ℝ) : Prop :=
  (P.cells : ℝ) ≤ if m = 1 then 1 + L/ε else C*d/ε

/-- The values at the terminal point and outside [a,b) do not affect any integral. -/
def background (P : Mesh) (A : Path n) : Path n := fun x =>
  ∑ i ∈ Finset.range P.cells,
    if x ∈ Ico (P.cut i) (P.cut (i+1)) then A (P.cut i) else 0

def interp (A B : Path n) (ζ : ℂ) : Path n := B + ζ • (A - B)

def family (P : Mesh) (A : Path n) (ε : ℝ) (j : ℕ) (x t : ℝ) (ζ : ℂ) :
    Compound n j := wedge j (U (interp A (background P A) ζ) ε x t)

def coefficient (P : Mesh) (A : Path n) (ε : ℝ) (j k : ℕ) (x t : ℝ) : Compound n j :=
  (k.factorial : ℂ)⁻¹ • iteratedDeriv k (family P A ε j x t) 0

def truncation (P : Mesh) (A : Path n) (ε : ℝ) (j N : ℕ) (x t : ℝ) : Compound n j :=
  ∑ k ∈ Finset.range (N+1), coefficient P A ε j k x t

/-- Canonical identification of degree one with the original coordinates. -/
def truncOne (P : Mesh) (A : Path n) (ε : ℝ) (N : ℕ) (x t : ℝ) : Mat n :=
  ∑ k ∈ Finset.range (N+1), (k.factorial : ℂ)⁻¹ •
    iteratedDeriv k (fun ζ : ℂ => U (interp A (background P A) ζ) ε x t) 0

def additive (j : ℕ) (F : Mat n) : Compound n j :=
  deriv (fun z : ℂ => wedge j (1 + z • F)) 0

def ordered (P : Mesh) (A : Path n) (ε : ℝ) (j : ℕ) (x t : ℝ) : Prop :=
  let W := coefficient P A ε j
  let B := background P A
  AnalyticOnNhd ℂ (family P A ε j x t) univ ∧
  (∀ ζ : ℂ, HasSum (fun k : ℕ => ζ^k • W k x t) (family P A ε j x t ζ)) ∧
  W 0 x t = wedge j (U B ε x t) ∧
  ∀ k : ℕ, W (k+1) x t =
    ε⁻¹ • (∫ u in t..x, W 0 x u * additive j (A u - B u) * W k u t)

def tailError (P : Mesh) (A : Path n) (ε : ℝ) (j N : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-S A j x t / ε) * ‖wedge j (U A ε x t) - truncation P A ε j N x t‖

def diskBounds (P : Mesh) (A : Path n) (m : ℕ) (ε a b C c₀ d : ℝ) : Prop :=
  degrees n fun j => intervalPairs a b fun x t =>
    ∀ R ∈ Icc 2 (c₀/d),
      let B := C / d^(j*(m-1)) * Real.exp (C*R*d/ε)
      (∀ ζ : ℂ, ‖ζ‖ ≤ R → Real.exp (-S A j x t/ε) * ‖family P A ε j x t ζ‖ ≤ B) ∧
      ∀ N, tailError P A ε j N x t ≤ B / R^N / (R-1)

def longDegree (C ε : ℝ) : ℕ := ⌈C/(ε * Real.log (1/ε))⌉₊

def degreesBound (P : Mesh) (A : Path n) (ε a b K C d : ℝ) : Prop :=
  let N := longDegree C ε
  degrees n fun j => intervalPairs a b fun x t =>
    tailError P A ε j ⌈C*d/ε⌉₊ x t ≤ Real.exp (-K*d/ε) ∧
    tailError P A ε j N x t ≤ Real.exp (-K/ε) ∧
    ∀ v : Exterior n j,
      let y := act (wedge j (U A ε x t)) v
      ‖act (truncation P A ε j N x t) v - y‖ ≤ Real.exp (-K/ε) * ‖y‖

def frozenBound (A : Path n) (a b K : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ u : ℝ, 0 ≤ u →
    ‖NormedSpace.exp (u • (A x - (alpha (A x) 0) • (1 : Mat n)))‖ ≤ K

def diagonalizable (A : Path n) (a b K : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∃ (P : Mat n) (l : Fin n → ℂ), P.det ≠ 0 ∧
    ‖P‖ * ‖P⁻¹‖ ≤ K ∧ A x = P * Matrix.diagonal l * P⁻¹

def frozenDegrees (A : Path n) (a b K : ℝ) (j : ℕ) : Prop :=
  (j = 1 ∧ frozenBound A a b K) ∨ (j ∈ Icc 1 n ∧ diagonalizable A a b K)

def pieces (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (a b : ℝ) : Prop :=
  P.onInterval a b ∧ ∀ i < P.cells, polyOn (p i) (P.cut i) (P.cut (i+1)) Q

def pieceCost (P : Mesh) (p : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range P.cells, (1 + (p i : ℝ))

def gevrey (τ M L₀ a b : ℝ) (A : Path n) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k A (Icc a b)) ∧
  ∀ k : ℕ, ∀ x ∈ Icc a b,
    ‖iteratedDerivWithin k A (Icc a b) x‖ ≤ M * L₀^k * (k.factorial : ℝ)^τ

def smoothRate (s ε : ℝ) : ℝ := ε ^ (s / (1+s))
def gevreyRate (τ ε : ℝ) : ℝ := ε * (Real.log (1/ε))^τ

/-- The regularity test takes the uniform bound, two endpoints and the whole path. -/
def frozenSharp (n : ℕ) (test : ℝ → ℝ → ℝ → Path n → Prop) (d : ℝ → ℝ) : Prop :=
  (∀ M L K : ℝ, 0 ≤ M → 0 ≤ L → 0 < K → ∃ C > (0 : ℝ), nearZero fun ε =>
    ∀ (a b : ℝ) (A : Path n), a ≤ b → b-a ≤ L → test M a b A →
      ∀ j, frozenDegrees A a b K j → intervalPairs a b fun x t =>
        growth A ε j x t ≤ S A j x t + C * d ε) ∧
  ∀ j ∈ Ico 1 n, ∃ (M K c : ℝ) (F : ℝ → Path n), 0 < M ∧ 0 < K ∧ 0 < c ∧
    nearZero fun ε => test M 0 1 (F ε) ∧ diagonalizable (F ε) 0 1 K ∧
      (∀ x ∈ Icc (0 : ℝ) 1, realMat (F ε x)) ∧ sharp (F ε) ε c (d ε) j 1 0
end Crossing
