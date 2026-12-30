module

public import Crossing.Merging

/-! Fixed-input cancellation, delay components and physical time corrections. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n k : ℕ}

/-- Natural coordinates are used to delete one of q+1 columns. In the domain
of Theorem 7.4 all the requested entries are in bounds. -/
def entryAt (Z : Mat n) (i j : ℕ) : ℂ :=
  if hi : i < n then if hj : j < n then Z ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def rotationUnit (n offset : ℕ) : Mat n :=
  Matrix.of fun i j =>
    if i.val = offset+1 ∧ j.val = offset then 1
    else if i.val = offset ∧ j.val = offset+1 then -1 else 0

namespace Passage
variable (P : Passage n k)
def offset := (P.G.before P.G.last).card
def q := P.G.before P.starIndex |>.card
def J₀ := rotationUnit n P.offset
def rotating (ω : ℝ) : Prop :=
  0 < P.starIndex ∧ P.skew ∧ 0 < ω ∧ rect P.Ω P.E P.E = ω • rect P.J₀ P.E P.E

def deleted (r : ℕ) : Mat P.q :=
  Matrix.of fun i j =>
    entryAt P.connector i.val (P.offset + if j.val < r then j.val else j.val+1)

def alternating : Vec n :=
  WithLp.toLp 2 fun i : Fin n =>
    if i ∈ P.E ∧ i.val - P.offset ≤ P.q then
      (-1 : ℂ)^(i.val-P.offset) * (P.deleted (i.val-P.offset)).det
    else 0

def w := unit P.alternating
def amplitude (i : ℕ) (v : Vec n) := act (rows P.connector (P.G.part i)) v

def d (ω : ℝ) (i : ℕ) : ℝ :=
  if i = P.starIndex then ‖P.amplitude i P.w‖
  else ω/2 * ‖P.amplitude i (act P.J₀ P.w)‖

def resonant (ω : ℝ) (j : ℕ) := 4 * Real.pi * (j : ℝ) / ω

def fixedInput (ω : ℝ) : Prop :=
  realVec P.w ∧ ‖P.w‖ = 1 ∧ supported P.E P.w ∧ P.amplitude P.starIndex P.w ≠ 0 ∧
  (∀ i j : Fin n, i.val = P.offset → j.val = P.offset+1 →
    0 < (P.w i).re ∧ (P.w j).re < 0) ∧
  (∀ i < P.starIndex, P.amplitude i P.w = 0) ∧
  (∀ i < P.G.count, ∀ j, P.amplitude i (act P.J₀ P.w) j ≠ 0) ∧
  ∀ i ≤ P.starIndex, 0 < P.d ω i

def suppression (ω b x₀ C c : ℝ) : Prop :=
  ∀ᶠ j in atTop,
    let l := resonant ω j
    ∀ x ∈ Icc x₀ b, ∀ i < P.starIndex,
      restrictVec (act (P.model l x) P.w) (P.G.part i) = 0 ∧
      ‖restrictVec (act (P.exact l x) P.w) (P.G.part i)‖ ≤ C * Real.exp (-c*l^2)

def delayed (b x : ℝ) : Set ℝ :=
  {l | 0 < l ∧ ∃ xe, P.hitAt l b P.w xe ∧ x < xe}

/-- Exact component, with relative error on EACH side of the centre. -/
def window (ω b x : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    let l := resonant ω j
    let width := (P.d ω 0)⁻¹ * Real.exp (-l * P.action 0 x)
    ∃ lo hi : ℝ, lo < l ∧ l < hi ∧
      connectedComponentIn (P.delayed b x) l = Ioo lo hi ∧
      |(l-lo)/width - 1| ≤ η ∧ |(hi-l)/width - 1| ≤ η

def mixtureEquation (ω α t : ℝ) : Prop :=
  let i := P.starIndex
  let bₛ := P.endpoint i
  α^2 * (P.d ω 0)^2 * Real.exp (2*P.γ 0*bₛ*t) +
    (P.d ω i)^2 * Real.exp (2*P.γ i*bₛ*t) = 1

def mixture (ω b : ℝ) : Prop :=
  (∀ α : ℝ, ∃! t, P.mixtureEquation ω α t) ∧
  ∀ B > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ α : ℝ, |α| ≤ B →
    let bₛ := P.endpoint P.starIndex
    let u := resonant ω j
    let l := u + α * Real.exp (-u * P.action 0 bₛ)
    ∃ xe t, P.hitAt l b P.w xe ∧ P.mixtureEquation ω α t ∧
      |(l*(1+xe) - l*(1+bₛ)) - t| ≤ η

def rotationSum (ω l x : ℝ) (v : Vec n) : ℝ :=
  ∑ i ∈ Finset.range P.G.count, Real.exp (2*l*P.action i x) *
    ‖P.amplitude i (act (NormedSpace.exp ((-l*ω/2) • P.J₀)) v)‖^2

def prepared (W : ℕ → Vec n) : Prop :=
  W P.starIndex = P.w ∧ ∀ i < P.starIndex,
    ‖W i‖ = 1 ∧ supported P.E (W i) ∧ act (rows P.connector (P.G.before i)) (W i) = 0 ∧
      P.amplitude i (W i) ≠ 0

def combination (a : ℕ → ℝ) (W : ℕ → Vec n) (l : ℝ) : Vec n :=
  ∑ i ∈ Finset.range (P.starIndex+1),
    (a i * Real.exp (-l * P.action i (P.endpoint P.starIndex))) • W i

def preparedInput (ω : ℝ) (a : ℕ → ℝ) (W : ℕ → Vec n) (l : ℝ) : Vec n :=
  act (NormedSpace.exp ((l*ω/2) • P.J₀)) (unit (P.combination a W l))

def manyEquation (a : ℕ → ℝ) (W : ℕ → Vec n) (t : ℝ) : Prop :=
  (∑ i ∈ Finset.range (P.starIndex+1),
    (a i)^2 * ‖P.amplitude i (W i)‖^2 *
    Real.exp (2 * P.γ i * P.endpoint P.starIndex * t)) = 1

def many (ω b : ℝ) : Prop :=
  (∃ W, P.prepared W ∧ ∀ i ≤ P.starIndex, realVec (W i)) ∧
  ∀ (a : ℕ → ℝ) (W : ℕ → Vec n), a P.starIndex = 1 → P.prepared W →
    Tendsto (fun l => ‖P.combination a W l‖) atTop (𝓝 1) ∧
    (∃! t, P.manyEquation a W t) ∧
    ∀ η > (0 : ℝ), ∀ᶠ l in atTop, ∃ xe t, P.hitAt l b (P.preparedInput ω a W l) xe ∧
      P.manyEquation a W t ∧ |l*(1+xe) - l*(1+P.endpoint P.starIndex) - t| ≤ η

def variableLimits (b : ℝ) : Prop :=
  P.limitSet b (fun v => ‖v‖ = 1 ∧ supported P.E v) = P.exitInterval ∧
  ∀ x ∈ P.exitInterval, ∃ (v : ℝ → Vec n) (y : ℝ → ℝ),
    Tendsto y atTop (𝓝 x) ∧ ∀ᶠ l in atTop,
      ‖v l‖ = 1 ∧ realVec (v l) ∧ supported P.E (v l) ∧ P.hitAt l b (v l) (y l)
end Passage
end Crossing
