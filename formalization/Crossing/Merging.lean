module

public import Crossing.Connection

/-! Coalescing crossings, (7.5)–(7.9). The eigenvalue weights come from the
physical blocks of D. The incoming order reverses the physical order. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n k : ℕ}

def tridiagonal (J : RMat n) : Prop :=
  ∀ i j, (Nat.dist i.val j.val = 1 → 0 < J i j) ∧ (1 < Nat.dist i.val j.val → J i j = 0)

def positiveMinors (Z : Mat n) (δ : ℝ) : Prop :=
  realMat Z ∧ degrees n fun j => ∀ I J : Index n j, δ ≤ (wedge j Z I J).re

def generates (A : Path n) : Prop :=
  ∀ x y : ℝ, x < y → Algebra.adjoin ℂ (A '' Ioo x y) = ⊤

def profile (ξ : Fin k → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(t^4)) * ∏ i, (t-ξ i)^2

/-- The free data of (7.5). Bounds, separation and skewness are tested separately. -/
structure Passage (n k : ℕ) where
  G : Groups n
  D : RMat n
  γ : ℕ → ℝ
  B : RMat n
  ξ : Fin k → ℝ
  σ : ℝ

def driftClass (G : Groups n) (D : RMat n) (γ : ℕ → ℝ) (M g : ℝ) : Prop :=
  G.valid ∧ 2 ≤ G.count ∧ 0 < g ∧ ‖D‖ ≤ M ∧ radial (cx D) g ∧
  G.diag (cx D) = cx D ∧ (G.cuts fun i => γ (i+1) + g ≤ γ i) ∧
  ∀ i < G.count, 0 < γ i ∧ ∀ z ∈ (block G (cx D) i).charpoly.roots, z.re = γ i

namespace Passage
variable (P : Passage n k)
def bounded (M g : ℝ) : Prop :=
  driftClass P.G P.D P.γ M g ∧ ‖P.B‖ ≤ M ∧ (∀ i, |P.ξ i| ≤ M) ∧ 0 < P.σ

def A (ε : ℝ) : Path n := fun x =>
  let h := Real.sqrt ε
  x • cx P.D + (h/P.σ * profile P.ξ (x/(P.σ*h))) • cx P.B

def free (s : ℝ) := NormedSpace.exp (s • cx P.D)
def central : Path n := fun t =>
  let u := P.σ^2*t^2/2
  profile P.ξ t • (P.free (-u) * cx P.B * P.free u)

def Z (w : ℝ × ℝ) : Mat n := U P.central 1 w.1 w.2
def connector : Mat n := limUnder (atTop ×ˢ atBot) P.Z

def hasConnection (C : ℝ) : Prop :=
  Integrable P.central ∧ Tendsto P.Z (atTop ×ˢ atBot) (𝓝 P.connector) ∧
  realMat P.connector ∧ P.connector.det ≠ 0 ∧ ‖P.connector‖ + ‖P.connector⁻¹‖ ≤ C

def exact (l x : ℝ) := U (P.A (1/l)) (1/l) x (-1)
def model (l x : ℝ) := P.free (l*x^2/2) * P.connector * P.free (-l/2)
def error (j : ℕ) (l x : ℝ) := wedge j (P.exact l x) - wedge j (P.model l x)

def differentiableError (l x C c : ℝ) : Prop :=
  let r := C * Real.exp (-c*l^2)
  let E := fun u y => P.exact u y - P.model u y
  ContDiffAt ℝ 2 (E l) x ∧ ContDiffAt ℝ 2 (fun u => E u x) l ∧
  (∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i (E l) x‖ ≤ r ∧
    ‖iteratedDeriv i (fun u => E u x) l‖ ≤ r) ∧
  degrees n fun j =>
    ContDiffAt ℝ 2 (P.error j l) x ∧ ContDiffAt ℝ 2 (fun u => P.error j u x) l ∧
    ∀ i : ℕ, i ≤ 2 →
      let X := iteratedDeriv i (P.error j l) x
      let L := iteratedDeriv i (fun u => P.error j u x) l
      ‖X‖ ≤ r ∧ ‖L‖ ≤ r ∧
      ∀ v : Exterior n j,
        let y := act (wedge j (P.exact l x)) v
        ‖act X v‖ ≤ r*‖y‖ ∧ ‖act L v‖ ≤ r*‖y‖

def E := P.G.part P.G.last
def starIndex := P.G.reach (P.G.size P.G.last)
def endpoint (i : ℕ) := Real.sqrt (P.γ P.G.last / P.γ i)
def action (i : ℕ) (x : ℝ) := (P.γ i*x^2 - P.γ P.G.last)/2
def Ω : Mat n := cx P.D - Matrix.diagonal (fun i => (P.γ (P.G.group i) : ℂ))
def skew : Prop := P.Ωᴴ = -P.Ω
def τ (ε : ℝ) : ℝ := open Classical in if P.skew then ε else ε * Real.log (1/ε)

def weightSum (j : ℕ) (x : ℝ) : ℝ :=
  (∑ l : Fin n, if l.val < j then P.γ (P.G.group l)*x^2 - P.γ (P.G.group l.rev) else 0) / 2

def incoming (l : ℝ) (v : Vec n) := act (P.free (-l/2)) v
def losses (l : ℝ) (v : Vec n) := lossList P.G P.connector (1/l) (P.incoming l v)

/-- The minimum ignores infinite losses, exactly as adjoining +∞. A finite
attaining index is explicitly required, including when earlier groups vanish. -/
def envelope (l : ℝ) (v : Vec n) (z : ℝ) : Prop :=
  IsLeast {y : ℝ | ∃ i ≤ P.starIndex, ∃ u : ℝ, P.losses l v i = (u : EReal) ∧
    y = Real.sqrt ((P.γ P.G.last + 2*u) / P.γ i)} z

def hitAt (l b : ℝ) (v : Vec n) (x : ℝ) : Prop :=
  firstReturn (P.A (1/l)) (1/l) (-1) b v x

def attained (l x C : ℝ) : Prop :=
  let ε := 1/l
  degrees n fun j =>
    |growth (P.A ε) ε j x (-1) - S (P.A ε) j x (-1)| ≤ C * P.τ ε ∧
    |S (P.A ε) j x (-1) - P.weightSum j x| ≤ C*ε ∧
    |growth (P.A ε) ε j x (-1) - P.weightSum j x| ≤ C * P.τ ε

def firstEnvelope (l b c C : ℝ) : Prop :=
  ∀ v : Vec n, ‖v‖ = 1 → c ≤ ‖restrictVec v P.E‖ →
    ∃ xe z : ℝ, P.hitAt l b v xe ∧ P.envelope l v z ∧
      |xe-z| ≤ C * P.τ (1/l) ∧ finiteError (P.losses l v P.starIndex) 0 (C/l)

def realizes (l C : ℝ) : Prop :=
  ∀ L : ℕ → EReal, decreasingLosses P.starIndex L →
    ∃ v : Vec n, realVec v ∧ ‖v‖ = 1 ∧ supported P.E v ∧
      realizesLosses P.starIndex L (P.losses l v) (C/l)

def superReturn (l b x₀ c C μ : ℝ) : Prop :=
  ∀ v : Vec n, ‖v‖ = 1 → c ≤ ‖restrictVec v P.E‖ →
    let r := C * Real.exp (-μ*l^2)
    (∃! z, z ∈ Icc x₀ b ∧ ‖act (P.model l z) v‖ = 1) ∧
    ∀ z ∈ Icc x₀ b, ‖act (P.model l z) v‖ = 1 →
      ∃ xe, P.hitAt l b v xe ∧ |xe-z| ≤ r ∧ |l*(1+xe) - l*(1+z)| ≤ r ∧
        ‖direction (P.A (1/l)) (1/l) (-1) v xe - act (P.model l z) v‖ ≤ r

/-- Arbitrary subsequences are permitted. A real unit input in E suffices for attainment. -/
def limitSet (b : ℝ) (test : Vec n → Prop) : Set ℝ :=
  {z | ∃ (l x : ℕ → ℝ) (v : ℕ → Vec n), Tendsto l atTop atTop ∧
    Tendsto x atTop (𝓝 z) ∧ ∀ᶠ i in atTop, 0 < l i ∧ test (v i) ∧ P.hitAt (l i) b (v i) (x i)}

def exitInterval := Icc (P.endpoint 0) (P.endpoint P.starIndex)
end Passage
end Crossing
