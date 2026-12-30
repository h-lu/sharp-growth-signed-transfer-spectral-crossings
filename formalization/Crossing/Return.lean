module

public import Crossing.Growth

/-! Observations, signed inputs and first level contact. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n : ℕ}

def normalized (A : Path n) (ε x t : ℝ) (v : Vec n) : Vec n :=
  Real.exp (-S A 1 x t/ε) • act (U A ε x t) v

def vectorLoss (A : Path n) (ε x t : ℝ) (v : Vec n) : ℝ :=
  -ε * Real.log ‖normalized A ε x t v‖

def observation {l : ℕ} (D : Matrix (Fin l) (Fin n) ℂ) (z zh : Vec n) (ε h : ℝ) : Prop :=
  let r := ‖act D zh‖
  let u := ‖act D z‖
  max (r - ‖D‖*h) 0 ≤ u ∧ u ≤ r + ‖D‖*h ∧
    (2*‖D‖*h < r → 0 < u ∧ |ε*Real.log u - ε*Real.log r| ≤ 2*ε*‖D‖*h/r)

def entry (A : Path n) (ε a a₀ b : ℝ) (v : Vec n) : Prop :=
  a < a₀ ∧ a₀ ≤ b ∧ ‖v‖ = 1 ∧ ∀ x ∈ Ioc a a₀, radius A ε a v x < 1

/-- Infimum in EReal includes the miss, as well as either endpoint and tangencies. -/
def hitLevel (a₀ b : ℝ) (f : ℝ → ℝ) (r : ℝ) : EReal :=
  sInf ((fun x : ℝ => (x : EReal)) '' {x ∈ Icc a₀ b | r ≤ f x})

def hit (A : Path n) (ε a a₀ b : ℝ) (v : Vec n) : EReal :=
  hitLevel a₀ b (level A ε a v) 0

def approx (a₀ b h : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a₀ b, |g x - f x| ≤ h

def bracket (a₀ b h : ℝ) (g : ℝ → ℝ) (xe : EReal) : Prop :=
  hitLevel a₀ b g (-h) ≤ xe ∧ xe ≤ hitLevel a₀ b g h

def clock (k : ℝ → ℝ) (ε a x : ℝ) : ℝ := (∫ u in a..x, k u) / ε

def clockData (k : ℝ → ℝ) (a b K : ℝ) : Prop :=
  IntegrableOn k (Icc a b) ∧ ∀ x ∈ Icc a b, 0 < k x ∧ k x ≤ K

def outward (A : Path n) (ε a a₀ p b κ : ℝ) (v : Vec n) : Prop :=
  entry A ε a a₀ b v ∧ p ∈ Icc a₀ b ∧ 0 < κ ∧
  (∀ x ∈ Icc a₀ p, level A ε a v x < 0) ∧
  ∀ x ∈ Icc p b, radial (A x) κ

def interiorTest (p b κ z h : ℝ) : Prop := p+h/κ ≤ z ∧ z ≤ b-h/κ

def clockEstimate (A : Path n) (ε a M κ K z xe h : ℝ) (v : Vec n) (k : ℝ → ℝ) : Prop :=
  |xe-z| ≤ h/κ ∧ |clock k ε a xe - clock k ε a z| ≤ K*h/(ε*κ) ∧
  ‖direction A ε a v xe - direction A ε a v z‖ ≤ 2*M*h/(ε*κ)

def approxLevel (P : Mesh) (A : Path n) (ε a : ℝ) (N : ℕ) (v : Vec n) (x : ℝ) : ℝ :=
  ε * Real.log ‖act (truncOne P A ε N x a) v‖

def degreeHit (P : Mesh) (A : Path n) (ε a b K M C : ℝ) : Prop :=
  let N := longDegree C ε
  let h := 2 * ε * Real.exp (-K/ε)
  ∀ v : Vec n, ‖v‖ = 1 →
    let f := level A ε a v
    let g := approxLevel P A ε a N v
    (∀ x ∈ Icc a b,
      let y := act (truncOne P A ε N x a) v
      y ≠ 0 ∧ ‖unit y - direction A ε a v x‖ ≤ 2*Real.exp (-K/ε)) ∧
    approx a b h f g ∧
    ∀ a₀, entry A ε a a₀ b v →
      bracket a₀ b h g (hit A ε a a₀ b v) ∧
      ∀ (Δ : ℝ) (sample : ℝ → ℝ), 0 ≤ Δ →
        (∀ x ∈ Icc a₀ b, sample x ∈ Icc a b ∧ |sample x - x| ≤ Δ) →
        approx a₀ b (h+M*Δ) f (g ∘ sample) ∧
        bracket a₀ b (h+M*Δ) (g ∘ sample) (hit A ε a a₀ b v)

def contactOrder (f : ℝ → ℝ) (a₀ b xe r ν μ : ℝ) : Prop :=
  0 < μ ∧ 0 < r ∧ 0 < ν ∧ xe + r ≤ b ∧
  (∀ x ∈ Ico a₀ xe, f x ≤ -μ * (min r (xe-x))^ν) ∧
  ∀ t ∈ Ioc 0 r, μ*t^ν ≤ f (xe+t)

end Crossing
