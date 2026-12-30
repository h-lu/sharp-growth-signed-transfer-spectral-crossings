module

public import Crossing.Blocks
public import Crossing.Return

/-! Two independent terminal volume measurements and their exact domains of validity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n : ℕ}

inductive Gauge where
  | largest
  | selected
  deriving DecidableEq

def twoSided (Z : Mat n) (r : ℝ) : Prop := ‖Z - 1‖ ≤ r ∧ ‖Z⁻¹ - 1‖ ≤ r

def recoveryAt (Z Y : Mat n) (ε C q : ℝ) : Prop :=
  Y.det ≠ 0 ∧ twoSided (Z * Y⁻¹) (C*(ε+q)) ∧
  ∀ v : Vec n, v ≠ 0 →
    |ε * Real.log (‖act Z v‖ / ‖act Y v‖)| ≤ C*ε^2 + ε*Real.log (1+C*q)

def simplePairs (G : Groups n) (A : Path n) (c b M₂ δ : ℝ) : Prop :=
  0 < δ ∧ ContDiffOn ℝ 2 A (Icc c b) ∧
  ∀ x ∈ Icc c b, realMat (A x) ∧ ‖iteratedDerivWithin 2 A (Icc c b) x‖ ≤ M₂ ∧
    (∀ z ∈ roots (A x), (roots (A x)).count z = 1 ∧
      ∀ w ∈ roots (A x), z ≠ w → δ ≤ ‖z-w‖) ∧
    ∀ i < G.count, G.size i = 1 ∨
      (G.size i = 2 ∧ alpha (A x) (G.q i - 1) = alpha (A x) (G.q i - 2))

def eigenFrame (G : Groups n) (A P : Path n) (c b F : ℝ) : Prop :=
  spectralFrame G A P c b F ∧ ContDiffOn ℝ 2 P (Icc c b) ∧
  ∀ x ∈ Icc c b, ‖iteratedDerivWithin 2 P (Icc c b) x‖ ≤ F ∧
    (∀ i j, i ≠ j → conjugated A P x i j = 0) ∧
    ∀ i j, i ≠ j → G.group i = G.group j → ∀ k, P x k i = conj (P x k j)

namespace Terminal
variable (T : Terminal n)

def J (i : ℕ) (x : ℝ) := prefixVolume (T.P x)ᴴ (T.G.headRows i)
def measured (g : Gauge) (Z : Mat n) (i : ℕ) : ℝ :=
  match g with
  | .largest => vol (T.G.q i) Z
  | .selected => prefixVolume ((T.P T.b)⁻¹ * Z) (T.G.headRows i)

def majorizes (M : ℕ → ℝ) : Prop :=
  T.G.cuts fun i => vol (T.G.q i) (T.Ux T.c) ≤ M i

def lossAt (g : Gauge) (M : ℕ → ℝ) (Z : Mat n) (i : ℕ) : ℝ :=
  S T.A (T.G.q i) T.b T.c + T.ε * Real.log (M i / T.measured g Z i)

def loss (g : Gauge) (M : ℕ → ℝ) (i : ℕ) : ℝ := T.lossAt g M (T.Ux T.b) i

def χ (i : ℕ) (x : ℝ) : ℝ :=
  let I := T.G.headRows i
  let J := T.G.tailRows i
  ‖rect (T.V x) J J‖ * ‖(rect (T.V x) I I)⁻¹‖

def Qof (g : Gauge) (M : ℕ → ℝ) (Z : Mat n) (x : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i < T.G.last, r = Real.exp (max (T.lossAt g M Z i) 0 / T.ε) * T.χ i x}
def Q (g : Gauge) (M : ℕ → ℝ) (x : ℝ) : ℝ := T.Qof g M (T.Ux T.b) x

def rowImage (x : ℝ) := T.H x * T.R
def sv (i : ℕ) (x : ℝ) := rowSV (rows (T.rowImage x) (T.G.part i))

def unionSV (x : ℝ) : Prop :=
  rowSV (T.rowImage x) = ∑ i ∈ Finset.range T.G.count, T.sv i x

def ordering (x r : ℝ) : Prop :=
  1 < r ∧ T.G.cuts fun i =>
    ∀ j ≤ i, ∀ l ∈ Ioo i T.G.count, ∀ u ∈ T.sv j x, ∀ v ∈ T.sv l x,
      0 < v ∧ r ≤ u/v

def decay (g : Gauge) (M : ℕ → ℝ) (C μ : ℝ) : Prop :=
  intervalPairs T.c T.b fun x p =>
    T.Q g M x ≤ C * Real.exp (-μ * (x-p)/T.ε) * T.Q g M p

def leadingTrace (i : ℕ) (t : ℝ) : ℝ :=
  (rect (T.D t) (T.G.headRows i) (T.G.headRows i)).trace.re

def volumeRatio (x err : ℝ) : Prop :=
  ∀ i < T.G.count,
    let q := T.G.q i
    let f := T.J i x / T.J i T.b *
      Real.exp (-S T.A q T.b x / T.ε + (∫ t in x..T.b, T.leadingTrace i t))
    ∃ r : ℝ, |r| ≤ err ∧ vol q (T.Ux x) / vol q (T.Ux T.b) = f * (1+r)

def pass (g : Gauge) (M : ℕ → ℝ) (cₛ : ℝ) : Prop :=
  g = .selected ∨ ∃ p ∈ Icc T.c T.b, T.Q g M p ≤ cₛ

def recovery (M : ℕ → ℝ) (C μ cₛ : ℝ) : Prop :=
  (∀ x ∈ Icc T.c T.b, T.unionSV x) ∧
  ∀ g : Gauge, T.decay g M C μ ∧
    (T.pass g M cₛ → ∀ x ∈ Icc T.c T.b,
      recoveryAt (T.Ux x) (T.Y x) T.ε C (T.Q g M x) ∧
      (T.correctedY x).det ≠ 0 ∧
      twoSided (T.Ux x * (T.correctedY x)⁻¹) (C*T.Q g M x)) ∧
    ∀ p ∈ Icc T.c T.b, T.Q g M p ≤ cₛ → ∀ x ∈ Icc p T.b,
      T.volumeRatio x (C*(T.ε + T.Q g M x)) ∧ T.ordering x (1/(C*T.Q g M x))

def gaps (i : ℕ) (x : ℝ) := gapIntegral T.G T.A T.c i x
def Δ : ℝ := if T.G.largest = 1 then T.ε else T.ε^(1 / ((T.G.largest : ℝ) + 1))

def rough (C : ℝ) : Prop := ∀ x ∈ Icc T.c T.b, T.G.cuts fun i =>
  T.χ i x ≤ Real.exp ((-T.gaps i x + C*T.Δ)/T.ε)

def fine (C : ℝ) : Prop := ∀ x ∈ Icc T.c T.b, T.G.cuts fun i =>
  T.χ i x ≤ C * Real.exp (-T.gaps i x / T.ε)

def phase (x : ℝ) : Mat n :=
  Matrix.diagonal fun l =>
    Complex.exp (-(∫ t in x..T.b, T.Λ t l l / (T.ε : ℂ) - T.D t l l))

def phaseYof (Z : Mat n) (x : ℝ) : Mat n := T.P x * T.phase x * T.Rof Z
def phaseY (x : ℝ) := T.phaseYof (T.Ux T.b) x
def ν (i : ℕ) (t : ℝ) := alpha (T.A t) (T.G.q i - 1)

def maxPrediction (v : Vec n) (x : ℝ) : EReal :=
  sSup {z : EReal | ∃ i < T.G.count,
    z = logWeight T.ε ‖act (rows T.R (T.G.part i)) v‖ -
      ((∫ t in x..T.b, T.ν i t) : ℝ)}

def quadrature (M : ℕ → ℝ) (C cₛ : ℝ) : Prop :=
  (∀ g : Gauge, T.pass g M cₛ → ∀ x ∈ Icc T.c T.b,
    recoveryAt (T.Ux x) (T.phaseY x) T.ε C (T.Q g M x)) ∧
  ∀ p ∈ Icc T.c T.b, (T.Q .largest M p ≤ cₛ ∨ T.Q .selected M p ≤ cₛ) →
    ∀ x ∈ Icc p T.b,
      (∀ v : Vec n, v ≠ 0 →
        finiteError (T.maxPrediction v x) (level T.A T.ε T.a v x) (C*T.ε)) ∧
      degrees n fun k =>
        |growth T.A T.ε k x T.a - (growth T.A T.ε k T.b T.a - S T.A k T.b x)| ≤ C*T.ε

def fixedMargin (M : ℕ → ℝ) (g : Gauge) (p σ C : ℝ) : Prop :=
  (T.G.cuts fun i => T.loss g M i ≤ T.gaps i p - σ) →
  ∀ x ∈ Icc p T.b, T.Q g M x ≤ Real.exp (-3*σ/(4*T.ε)) ∧
    T.ordering x (Real.exp (σ/(2*T.ε))) ∧
    twoSided (T.Ux x * (T.correctedY x)⁻¹) (C * Real.exp (-σ/(2*T.ε)))

def sufficient (M : ℕ → ℝ) (g : Gauge) (p r : ℝ) : Prop :=
  T.G.cuts fun i => r ≤ T.gaps i p - max (T.loss g M i) 0

def weakMargin (M : ℕ → ℝ) (g : Gauge) (p C₀ C cₛ : ℝ) : Prop :=
  (T.G.cuts fun i => max (T.loss g M i) 0 ≤ T.gaps i p + C₀*T.Δ) →
    (g = .selected ∨ T.Q g M T.b ≤ cₛ) →
    ∀ x ∈ Icc p T.b, ∀ v : Vec n, v ≠ 0 →
      |T.ε * Real.log (‖act (T.Ux x) v‖ / ‖act (T.Y x) v‖)| ≤ C*T.Δ

/-- Only the true trajectory is subject to the entry and outward tests. -/
def predictedReturn (Y : Path n) (p κ K C : ℝ) : Prop :=
  ∀ (v : Vec n) (a₀ : ℝ) (k : ℝ → ℝ), clockData k T.a T.b K →
    outward T.A T.ε T.a a₀ p T.b κ v →
    ∀ z ∈ Icc p T.b, ‖act (Y z) v‖ = 1 →
      |level T.A T.ε T.a v z| ≤ C*T.ε^2 ∧
      ‖act (T.Ux z) v - act (Y z) v‖ ≤ C*T.ε ∧
      ((∃ xe, firstReturn T.A T.ε T.a T.b v xe) ∨ interiorTest p T.b κ z (C*T.ε^2) →
        ∃ xe, firstReturn T.A T.ε T.a T.b v xe ∧ |xe-z| ≤ C*T.ε^2 ∧
          |clock k T.ε T.a xe - clock k T.ε T.a z| ≤ C*T.ε ∧
          ‖direction T.A T.ε T.a v xe - act (Y z) v‖ ≤ C*T.ε)

def inputApprox (Z : Mat n) (M : ℕ → ℝ) (C : ℝ) : Prop :=
  let r := Real.exp (-1/T.ε)
  let Uₛ := fun x => U T.A T.ε x T.b * Z
  let Mₛ := fun i => (1+r)^(T.G.q i) * M i
  Z.det ≠ 0 ∧ ‖(T.Ux T.b)⁻¹ * Z - 1‖ ≤ r ∧
  (∀ x ∈ Icc T.a T.b, ‖Uₛ x * (T.Ux x)⁻¹ - 1‖ ≤ r) ∧
  (T.G.cuts fun i => vol (T.G.q i) (Uₛ T.c) ≤ Mₛ i) ∧
  ∀ g : Gauge,
    (T.G.cuts fun i =>
      |T.measured g Z i / T.measured g (T.Ux T.b) i - 1| ≤ C*r ∧
      |T.lossAt g Mₛ Z i - T.loss g M i| ≤ C*T.ε*r) ∧
    ∀ x ∈ Icc T.c T.b, T.Qof g Mₛ Z x ≤ (1+C*r) * T.Q g M x
end Terminal
end Crossing
