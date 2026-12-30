module

public import Crossing.Recovery
public import Crossing.Cancellation

/-! Counterexamples and concrete passages from §§5–7. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Examples

def tangency (ξ : ℝ) : Path 1 :=
  fun x => deriv (fun y : ℝ => y*(y-1)^2*(y-2) + ξ*y) x • (1 : Mat 1)

def twoGroups (n : ℕ) : Groups n :=
  ⟨2, fun i => if i.val = 0 then 0 else 1⟩

def experiment {n : ℕ} (A : Path n) (ε : ℝ) : Terminal n :=
  ⟨twoGroups n, A, -1, 0, 1, ε, fun _ => 1, fun _ => 0, fun x => U A ε x 0⟩

def actualCap {n : ℕ} (T : Terminal n) (i : ℕ) := vol (T.G.q i) (T.Ux T.c)

def smoothEntry {n : ℕ} (A : Path n) (ε : ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k A (Icc (-1 : ℝ) 1)) ∧
  (∀ x ∈ Icc (-1 : ℝ) 1, realMat (A x)) ∧
  ∀ v : Vec n, ‖v‖ = 1 → entry A ε (-1) 0 1 v

def comparable (x y c C : ℝ) : Prop := c*y ≤ x ∧ x ≤ C*y

/-- Example 6.3. The lower left entry is retained when trueImage is true. -/
def shear (u r ε x : ℝ) (trueImage : Bool) : Mat 2 :=
  Real.exp ((x-u)/ε) •
    (!![(Real.exp ((x-r)/ε) : ℂ), 0; (if trueImage then 1 else 0), 1] : Mat 2)

def shearPath (A : Path 2) (u r ε : ℝ) : Prop :=
  smoothEntry A ε ∧ ∀ x ∈ Icc (0 : ℝ) 1, A x = !![2, 0; 0, 1] ∧
    U A ε x (-1) = shear u r ε x true

def shearSigns (A : Path 2) (p r ε C : ℝ) : Prop :=
  let T := experiment A ε
  let W := actualCap T
  let h := ε/2 * Real.log (1+Real.exp (2*(r-p)/ε))
  let ratio := fun v => ε * Real.log (‖act (T.Ux p) v‖ / ‖act (T.Y p) v‖)
  |T.loss .selected W 0 - r| ≤ C*ε ∧
  |ε * Real.log (T.Q .selected W p) - (r-p)| ≤ C*ε ∧
  ratio (coord 2 0) = h ∧ ratio (coord 2 0 - coord 2 1) = -h

def shearThreshold (A : Path 2) (p ε μ c C : ℝ) : Prop :=
  let T := experiment A ε
  let W := actualCap T
  let h := ε^μ
  let r := p + ε*Real.log h
  let v := unit ((-h) • coord 2 0 + coord 2 1)
  |T.loss .largest W 0 - r| ≤ C*ε ∧
  comparable (T.Q .largest W p) h c C ∧ ‖T.Ux p * (T.Y p)⁻¹ - 1‖ = h ∧
  ‖act (T.Y p) v‖ = 1 ∧
  ∃ t : ℝ, firstReturn A ε (-1) 1 v (p+ε*t) ∧
    Real.exp (4*t) + (1-h)^2 * Real.exp (2*t) = 2 ∧ |t-h/3| ≤ C*h^2

/-- Superdiagonal nilpotent and the closing matrix unit. -/
def jordan (r : ℕ) : Mat r :=
  Matrix.of fun i j => if i.val+1 = j.val then 1 else 0
def closing (r : ℕ) : Mat r :=
  Matrix.of fun i j => if i.val+1 = r ∧ j.val = 0 then 1 else 0

def pulseAverage (r : ℕ) (u : ℝ → ℝ) := ∫ t in (0 : ℝ)..1, (u t)^(1/(r : ℝ))
def pulse (r : ℕ) (u : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k u) ∧ Function.Periodic u 1 ∧ (∀ x, 0 ≤ u x) ∧
  (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, u x ≠ 0 → x ∈ Icc a b) ∧
  (∫ x in (0 : ℝ)..1, u x) = 1 ∧
  ((r : ℝ)-1)^2 * pulseAverage r u < Real.log (1 + 1/(r.factorial : ℝ))

def pulseRate (r : ℕ) (u : ℝ → ℝ) : ℝ :=
  let P := U (fun t => jordan r + u t • closing r) 1 1 0
  Real.log (sSup {y : ℝ | ∃ z ∈ roots P, y = ‖z‖})

def pulseScale (r : ℕ) (ε : ℝ) := ε ^ (1 / ((r : ℝ)+1))
def slowBlock (r : ℕ) (u : ℝ → ℝ) (ε x : ℝ) : Mat r :=
  let d := pulseScale r ε
  jordan r + (d^r * u (x*d/ε)) • closing r

def pulseGenerator (r : ℕ) (u : ℝ → ℝ) (ε x : ℝ) : Mat (r+1) :=
  3 • (1 : Mat (r+1)) + Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if j.val = 0 then 0 else entryAt (slowBlock r u ε x) (i.val-1) (j.val-1)

def pulseMatrix (r : ℕ) (u : ℝ → ℝ) (u₀ r₀ ε x : ℝ) (trueImage : Bool) : Mat (r+1) :=
  let F := U (slowBlock r u ε) ε x 0
  Real.exp ((3*x-u₀)/ε) • Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then (Real.exp ((x-r₀)/ε) : ℂ) else 0)
    else if j.val = 0 then (if trueImage then entryAt F (i.val-1) 0 else 0)
    else entryAt F (i.val-1) (j.val-1)

def pulseEffect (r : ℕ) (u : ℝ → ℝ) (p C₁ ε c C : ℝ) (A : Path (r+1)) : Prop :=
  let d := pulseScale r ε
  let γ := pulseRate r u
  let α := pulseAverage r u
  let r₀ := p - (γ+α)*d*p/2
  let u₀ := 3*p + γ*d*p + C₁*ε
  let z := (u₀+r₀)/4
  let T := experiment A ε
  let W := actualCap T
  let v := coord (r+1) 0
  smoothEntry A ε ∧ cs 0 1 C (-1) 1 A ∧
  (∀ x ∈ Icc (0 : ℝ) 1, A x = pulseGenerator r u ε x ∧
    T.Ux x = pulseMatrix r u u₀ r₀ ε x true ∧ T.Y x = pulseMatrix r u u₀ r₀ ε x false ∧
    1/2 ≤ gap T.G A 0 x ∧ radial (A x) 1) ∧
  |T.loss .largest W 0 - r₀| ≤ C*ε ∧ T.Q .largest W 1 ≤ Real.exp (-c/ε) ∧
  0 < T.gaps 0 p - T.loss .largest W 0 ∧
  |T.gaps 0 p - T.loss .largest W 0 - (γ-α)*d*p/2| ≤ C*ε ∧
  z ∈ Icc p 1 ∧ ‖act (T.Y z) v‖ = 1 ∧ |z-p-(γ-α)*d*p/8| ≤ C*ε ∧
  radius A ε (-1) v p ∈ Icc c (1/2) ∧
  comparable |ε * Real.log (‖act (T.Ux p) v‖ / ‖act (T.Y p) v‖)| d c C ∧
  ∃ xe, firstReturn A ε (-1) 1 v xe ∧ |xe-p| ≤ C*ε ∧
    comparable (z-xe) d c C ∧ comparable ((z-xe)/ε) (d/ε) c C

end Examples
end Crossing
