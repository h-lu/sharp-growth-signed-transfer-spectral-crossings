module

public import Crossing.Base

/-! Ordered groups of arbitrary positive ranks. Block indices start at zero, so q i
is the number of coordinates through and including block i. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n : ℕ}
abbrev Rows (n : ℕ) := Finset (Fin n)

structure Groups (n : ℕ) where
  count : ℕ
  group : Fin n → ℕ

namespace Groups
def valid (G : Groups n) : Prop :=
  0 < G.count ∧ Monotone G.group ∧ (∀ i, G.group i < G.count) ∧
    ∀ j < G.count, ∃ i, G.group i = j

def last (G : Groups n) := G.count - 1
def part (G : Groups n) (i : ℕ) : Rows n := Finset.univ.filter (fun k => G.group k = i)
def before (G : Groups n) (i : ℕ) : Rows n := Finset.univ.filter (fun k => G.group k < i)
def headRows (G : Groups n) (i : ℕ) : Rows n := G.before (i+1)
def tailRows (G : Groups n) (i : ℕ) : Rows n := Finset.univ.filter (fun k => i < G.group k)
def q (G : Groups n) (i : ℕ) : ℕ := (G.headRows i).card
def size (G : Groups n) (i : ℕ) : ℕ := (G.part i).card
def largest (G : Groups n) : ℕ := (Finset.range G.count).sup G.size
def reach (G : Groups n) (r : ℕ) : ℕ := sInf {i : ℕ | i < G.count ∧ r ≤ G.q i}
def cuts (G : Groups n) (f : ℕ → Prop) : Prop := ∀ i < G.last, f i

def diag (G : Groups n) (Z : Mat n) : Mat n :=
  Matrix.of fun i j => if G.group i = G.group j then Z i j else 0

def off (G : Groups n) (Z : Mat n) := Z - G.diag Z

def lowerUnit (G : Groups n) (Z : Mat n) : Prop :=
  ∀ i j, G.group i ≤ G.group j → Z i j = (1 : Mat n) i j
end Groups

def rect (Z : Mat n) (I J : Rows n) : Matrix I J ℂ :=
  Z.submatrix (fun i => i.val) (fun j => j.val)

def rows (Z : Mat n) (I : Rows n) : Matrix I (Fin n) ℂ :=
  Z.submatrix (fun i => i.val) id

def restrictVec (v : Vec n) (I : Rows n) : Vect I :=
  WithLp.toLp 2 (fun i : I => v i.val)

def supported (I : Rows n) (v : Vec n) := ∀ i ∉ I, v i = 0

def block (G : Groups n) (Z : Mat n) (i : ℕ) := rect Z (G.part i) (G.part i)

def prefixVolume (Z : Mat n) (I : Rows n) : ℝ :=
  let R := rows Z I
  Real.sqrt ‖(R * Rᴴ).det‖

def priorProjection (G : Groups n) (Z : Mat n) (i : ℕ) : Mat n :=
  let T := rows Z (G.before i)
  Tᴴ * (T * Tᴴ)⁻¹ * T

/-- Hermitian projection on the right. T is empty for the first block. -/
def residualRows (G : Groups n) (Z : Mat n) : Mat n :=
  Matrix.of fun i j => (Z * (1 - priorProjection G Z (G.group i))) i j

def lowerFactor (G : Groups n) (Z : Mat n) : Mat n :=
  Z * (residualRows G Z)⁻¹

def gap (G : Groups n) (A : Path n) (i : ℕ) (x : ℝ) : ℝ :=
  alpha (A x) (G.q i - 1) - alpha (A x) (G.q i)

def gapIntegral (G : Groups n) (A : Path n) (c : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∫ t in c..x, gap G A i t

def diffAt (P : Path n) (c b x : ℝ) : Mat n := derivWithin P (Icc c b) x
def connection (P : Path n) (c b x : ℝ) : Mat n := (P x)⁻¹ * diffAt P c b x
def conjugated (A P : Path n) (x : ℝ) : Mat n := (P x)⁻¹ * A x * P x

/-- No smoothness is imposed before c beyond integrability. -/
def separated (G : Groups n) (A : Path n) (a c b M L g : ℝ) : Prop :=
  G.valid ∧ 2 ≤ G.count ∧ a ≤ c ∧ c < b ∧ b-a ≤ L ∧ 0 < g ∧
  IntegrableOn A (Icc a b) ∧ ContDiffOn ℝ 1 A (Icc c b) ∧
  ∀ x ∈ Icc c b, ‖A x‖ + ‖diffAt A c b x‖ ≤ M ∧ G.cuts (fun i => g ≤ gap G A i x)

def spectralFrame (G : Groups n) (A P : Path n) (c b F : ℝ) : Prop :=
  ContDiffOn ℝ 1 P (Icc c b) ∧ ∀ x ∈ Icc c b,
    (P x).det ≠ 0 ∧ ‖P x‖ ≤ F ∧ ‖(P x)⁻¹‖ ≤ F ∧ ‖diffAt P c b x‖ ≤ F ∧
    let Z := conjugated A P x
    G.diag Z = Z ∧
    ∀ i < G.count, (((block G Z i).charpoly.roots).map Complex.re).sort (· ≥ ·) =
      ((parts (A x)).drop (G.before i).card).take (G.size i)

/-- Raw functions and endpoints only. No inequality or equation is stored as data. -/
structure Terminal (n : ℕ) where
  G : Groups n
  A : Path n
  a : ℝ
  c : ℝ
  b : ℝ
  ε : ℝ
  P : Path n
  K : Path n
  V : Path n

namespace Terminal
variable (T : Terminal n)

def Λ (x : ℝ) := conjugated T.A T.P x
def D (x : ℝ) := connection T.P T.c T.b x
def B (x : ℝ) := T.P x * (1 + T.K x)
def Ux (x : ℝ) := U T.A T.ε x T.a
def X := (T.B T.c)⁻¹ * T.Ux T.c
def H (x : ℝ) := T.V x * (T.V T.b)⁻¹
def Rof (Z : Mat n) := residualRows T.G ((T.P T.b)⁻¹ * Z)
def R := T.Rof (T.Ux T.b)
def Yof (Z : Mat n) (x : ℝ) := T.P x * T.H x * T.Rof Z
def Y (x : ℝ) := T.Yof (T.Ux T.b) x
def correctedY (x : ℝ) := T.B x * T.H x * T.R

def rhsK (x : ℝ) : Mat n :=
  let W := T.D x * (1 + T.K x)
  T.ε⁻¹ • (T.Λ x * T.K x - T.K x * T.Λ x) - T.G.off W + T.K x * T.G.diag W

def rhsV (x : ℝ) : Mat n :=
  (T.Λ x - T.ε • T.G.diag (T.D x) - T.ε • T.G.diag (T.D x * T.K x)) * T.V x

/-- (5.6), (5.8) with opposite end conditions. No forward decay is postulated. -/
def equations (H₀ : ℝ) : Prop :=
  let I := Icc T.c T.b
  ContDiffOn ℝ 1 T.K I ∧ ContDiffOn ℝ 1 T.V I ∧ T.V T.c = 1 ∧
  (∀ i j, T.G.group j < T.G.group i → T.K T.c i j = 0) ∧
  (∀ i j, T.G.group i < T.G.group j → T.K T.b i j = 0) ∧
  ∀ x ∈ I, T.G.diag (T.K x) = 0 ∧ ‖T.K x‖ ≤ H₀*T.ε ∧ T.G.diag (T.V x) = T.V x ∧
    HasDerivWithinAt T.K (T.rhsK x) I x ∧ HasDerivWithinAt T.V (T.ε⁻¹ • T.rhsV x) I x

def data (M L g F H₀ : ℝ) : Prop :=
  separated T.G T.A T.a T.c T.b M L g ∧ spectralFrame T.G T.A T.P T.c T.b F ∧
  T.equations H₀

def factorization (C μ : ℝ) : Prop :=
  (∀ x ∈ Icc T.c T.b, (T.B x).det ≠ 0 ∧ (T.V x).det ≠ 0 ∧ T.Ux x = T.B x * T.V x * T.X) ∧
  intervalPairs T.c T.b fun x p => ∀ i < T.G.count, ∀ j < i,
    ‖block T.G (T.V x) i * (block T.G (T.V p) i)⁻¹‖ *
    ‖block T.G (T.V p) j * (block T.G (T.V x) j)⁻¹‖ ≤ C * Real.exp (-μ*(x-p)/T.ε)

def rowIdentity : Prop :=
  T.R = T.V T.b * residualRows T.G T.X ∧
  ∀ x ∈ Icc T.c T.b, T.Ux x =
    T.B x * (T.V x * lowerFactor T.G T.X * (T.V x)⁻¹) * T.H x * T.R
end Terminal
end Crossing
