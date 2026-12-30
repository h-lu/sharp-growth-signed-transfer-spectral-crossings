module

public import Crossing.Blocks

/-! Weighted connection matrices, arbitrary unrelated incoming and outgoing blocks,
and extended losses. No logarithm of a zero minor is evaluated in ℝ. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n : ℕ}

def invBound (Z : Mat n) (B : ℝ) : Prop := Z.det ≠ 0 ∧ ‖Z‖ ≤ B ∧ ‖Z⁻¹‖ ≤ B

/-- Quantitative maximal rank. For a wide rectangle test its adjoint. -/
def maximalRank (Z : Mat n) (I J : Rows n) (δ : ℝ) : Prop :=
  let R := rect Z I J
  if I.card ≤ J.card then ∀ v : Vect I, δ*‖v‖ ≤ ‖act Rᴴ v‖
  else ∀ v : Vect J, δ*‖v‖ ≤ ‖act R v‖

def kernelDistance (G : Groups n) (Z : Mat n) (z : Vec n) (i : ℕ) : ℝ :=
  Metric.infDist (unit z) {u : Vec n | act (rows Z (G.headRows i)) u = 0}

def lossList (G : Groups n) (Z : Mat n) (ε : ℝ) (z : Vec n) (i : ℕ) : EReal :=
  -logWeight ε (kernelDistance G Z z i)

def decreasingLosses (r : ℕ) (l : ℕ → EReal) : Prop :=
  l r = 0 ∧ ∀ i ≤ r, 0 ≤ l i ∧ ∀ j ≤ i, l i ≤ l j

/-- An infinite entry requires an exact kernel hit. -/
def realizesLosses (r : ℕ) (l L : ℕ → EReal) (h : ℝ) : Prop :=
  ∀ i ≤ r, (l i = ⊤ ∧ L i = ⊤) ∨ ∃ u v : ℝ,
    l i = (u : EReal) ∧ L i = (v : EReal) ∧ |v-u| ≤ h

structure Side (n : ℕ) where
  G : Groups n
  a : ℕ → ℝ
  H : Mat n
  T : Mat n

namespace Side
variable (D : Side n)

def valid (ε τ B : ℝ) : Prop :=
  D.G.valid ∧ AntitoneOn D.a (Iio D.G.count) ∧ invBound D.T B ∧ D.G.diag D.H = D.H ∧
  ∀ i < D.G.count, (block D.G D.H i).det ≠ 0 ∧
    ‖block D.G D.H i‖ ≤ Real.exp (τ/ε) ∧ ‖(block D.G D.H i)⁻¹‖ ≤ Real.exp (τ/ε)

def V (ε : ℝ) : Mat n :=
  Matrix.diagonal (fun k => (Real.exp (D.a (D.G.group k) / ε) : ℂ)) * D.H

def weight {j : ℕ} (I : Index n j) : ℝ := ∑ k, D.a (D.G.group (I k))
def leading (j : ℕ) : ℝ := ∑ k : Fin n, if k.val < j then D.a (D.G.group k) else 0

def incident (ε : ℝ) (v : Vec n) := act (D.V ε * D.T) v
def gapAtEntry (g : ℝ) : Prop := ∀ i ∈ Ioo 0 D.G.count, D.a i + g ≤ D.a 0
end Side

def weighted (out inn : Side n) (Z : Mat n) (ε : ℝ) : Mat n :=
  out.T * out.V ε * Z * inn.V ε * inn.T

def prefixMax (out : Side n) (L : ℕ → EReal) (r : ℕ) : EReal :=
  sSup {z : EReal | ∃ i ≤ r, z = (out.a i : EReal) - L i}

def minorMax (out inn : Side n) (Z : Mat n) (ε : ℝ) (j : ℕ) : EReal :=
  sSup {z : EReal | ∃ I J : Index n j, z =
    ((out.weight I + inn.weight J : ℝ) : EReal) + logWeight ε ‖wedge j Z I J‖}

def connectionEstimates (out inn : Side n) (Z : Mat n) (ε τ C : ℝ) : Prop :=
  let W := weighted out inn Z ε
  (∀ v : Vec n, ‖v‖ = 1 →
    let z := inn.incident ε v
    let L := lossList out.G Z ε z
    decreasingLosses out.G.last L ∧
    finiteError (prefixMax out L out.G.last)
      (ε * Real.log ‖act W v‖ - ε * Real.log ‖z‖) (C*τ)) ∧
  degrees n fun j => finiteError (minorMax out inn Z ε j) (ε * Real.log (vol j W)) (C*τ)

def allRectangles (out inn : Side n) (Z : Mat n) (δ : ℝ) : Prop :=
  ∀ i < out.G.count, ∀ k < inn.G.count,
    maximalRank Z (out.G.headRows i) (inn.G.headRows k) δ

def onIncoming (out inn : Side n) (Z : Mat n) (δ : ℝ) : Prop :=
  ∀ i ≤ out.G.reach (inn.G.size 0), maximalRank Z (out.G.headRows i) (inn.G.part 0) δ

def incomingEstimate (out inn : Side n) (Z : Mat n) (ε τ g c C : ℝ) : Prop :=
  let r := out.G.reach (inn.G.size 0)
  inn.gapAtEntry g → ∀ v : Vec n, ‖v‖ = 1 → c ≤ ‖restrictVec (act inn.T v) (inn.G.part 0)‖ →
    let z := inn.incident ε v
    let L := lossList out.G Z ε z
    |ε*Real.log ‖z‖ - inn.a 0| ≤ C*τ ∧ finiteError (L r) 0 (C*ε) ∧
    ∃ s t : ℝ, prefixMax out L out.G.last = (s : EReal) ∧
      prefixMax out L r = (t : EReal) ∧ |s-t| ≤ C*ε

def attainable (out inn : Side n) (Z : Mat n) (ε C : ℝ) : Prop :=
  let r := out.G.reach (inn.G.size 0)
  ∀ l : ℕ → EReal, decreasingLosses r l →
    ∃ v : Vec n, ‖v‖ = 1 ∧ supported (inn.G.part 0) (act inn.T v) ∧
      realizesLosses r l (lossList out.G Z ε (inn.incident ε v)) (C*ε)
end Crossing
