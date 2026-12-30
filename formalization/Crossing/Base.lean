module

public import Mathlib

/-! Finite dimensional dynamics and ordered spectra, (1.1)–(1.4).
All rectangular and square matrix norms below are induced by the Euclidean norm. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev RMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Path (n : ℕ) := ℝ → Mat n
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Vect (ι : Type) := EuclideanSpace ℂ ι
abbrev Index (n j : ℕ) := Fin j ↪o Fin n
abbrev Exterior (n j : ℕ) := Vect (Index n j)
abbrev Compound (n j : ℕ) := Matrix (Index n j) (Index n j) ℂ
variable {n : ℕ}

def cx (A : RMat n) : Mat n := A.map Complex.ofReal

def realMat (A : Mat n) : Prop := ∀ i j, (A i j).im = 0
def realVec (v : Vec n) : Prop := ∀ i, (v i).im = 0

def act {ι κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (v : Vect κ) :
    Vect ι := Matrix.toEuclideanLin A v

def unit {ι : Type} [Fintype ι] (v : Vect ι) : Vect ι := (‖v‖)⁻¹ • v
def coord (n k : ℕ) : Vec n := WithLp.toLp 2 (fun i : Fin n => if i.val = k then (1 : ℂ) else 0)

/-- Orthonormal increasing wedges. In particular at j = n the sole entry is det A. -/
def wedge (j : ℕ) (A : Mat n) : Compound n j :=
  Matrix.of fun I J => (A.submatrix I J).det

def vol (j : ℕ) (A : Mat n) : ℝ := ‖wedge j A‖

/-- Singular values with multiplicity, one per row when the matrix is wide. -/
def rowSV {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    Multiset ℝ := ((A * Aᴴ).charpoly.roots).map (fun z => Real.sqrt z.re)

def roots (A : Mat n) : Multiset ℂ := A.charpoly.roots
def parts (A : Mat n) : List ℝ := ((roots A).map Complex.re).sort (· ≥ ·)
/-- Zero-based indexing. Only in-range indices are used for spectral cuts. -/
def alpha (A : Mat n) (i : ℕ) : ℝ := (parts A)[i]?.getD 0
def sigma (j : ℕ) (A : Mat n) : ℝ := ((parts A).take j).sum
def S (A : Path n) (j : ℕ) (x t : ℝ) : ℝ := ∫ u in t..x, sigma j (A u)

def diskCap (m : ℕ) (ρ : ℝ) (A : Mat n) : Prop :=
  ∀ z : ℂ, ((roots A).filter fun w => ‖w - z‖ ≤ ρ).card ≤ m

def cs {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (β M a b : ℝ) (f : ℝ → F) : Prop :=
  let I := Icc a b
  ContDiffOn ℝ k f I ∧
  (∀ l ≤ k, ∀ x ∈ I, ‖iteratedDerivWithin l f I x‖ ≤ M) ∧
  ∀ x ∈ I, ∀ y ∈ I,
    ‖iteratedDerivWithin k f I x - iteratedDerivWithin k f I y‖ ≤ M * |x-y| ^ β

def regular (s M a b : ℝ) (A : Path n) : Prop :=
  if s ≤ 1 then cs 0 s M a b A else cs 1 (s-1) M a b A

def admissible (m : ℕ) (s M L ρ a b : ℝ) (A : Path n) : Prop :=
  a ≤ b ∧ b - a ≤ L ∧ regular s M a b A ∧ ∀ x ∈ Icc a b, diskCap m ρ (A x)

def parameters (n m : ℕ) (s M L ρ : ℝ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ 0 < s ∧ s ≤ 2 ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 < ρ

def theta (m : ℕ) (s : ℝ) : ℝ :=
  if m = 1 then min s 1 else min (s / ((m : ℝ) + s)) (1 / (m : ℝ))
def scale (m : ℕ) (s ε : ℝ) : ℝ := ε ^ theta m s
def saturated (m : ℕ) (s : ℝ) : Prop := (m : ℝ) / ((m : ℝ) - 1) ≤ s

/-- Time-ordered Peano–Baker terms, with oriented integration also for x < t. -/
def term (A : Path n) (ε t : ℝ) : ℕ → Path n
  | 0 => fun _ => 1
  | k+1 => fun x => ε⁻¹ • (∫ u in t..x, A u * term A ε t k u)

def U (A : Path n) (ε x t : ℝ) : Mat n := ∑' k, term A ε t k x

def solves (A : Path n) (ε a b t : ℝ) (Y : Path n) : Prop :=
  Y t = 1 ∧ AbsolutelyContinuousOnInterval Y a b ∧
  ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt Y (ε⁻¹ • (A x * Y x)) x

def fundamental (A : Path n) (ε a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    let Y := fun x => U A ε x t
    solves A ε a b t Y ∧
    (∀ Z, solves A ε a b t Z → EqOn Z Y (Icc a b)) ∧
    ∀ x ∈ Icc a b, Summable (fun k => ‖term A ε t k x‖) ∧
      Y x = 1 + ε⁻¹ • (∫ u in t..x, A u * Y u) ∧
      (ContinuousOn A (Icc a b) → HasDerivWithinAt Y (ε⁻¹ • (A x * Y x)) (Icc a b) x) ∧
      ((∀ y ∈ Icc a b, realMat (A y)) → realMat (Y x)) ∧
      (Y x).det ≠ 0 ∧ U A ε t x = (Y x)⁻¹ ∧
      ∀ z ∈ Icc a b, U A ε x z * U A ε z t = Y x

def intervalPairs (a b : ℝ) (test : ℝ → ℝ → Prop) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ Icc t b, test x t
def degrees (n : ℕ) (test : ℕ → Prop) : Prop := ∀ j ∈ Icc 1 n, test j

def growth (A : Path n) (ε : ℝ) (j : ℕ) (x t : ℝ) : ℝ :=
  ε * Real.log (vol j (U A ε x t))
def radius (A : Path n) (ε a : ℝ) (v : Vec n) (x : ℝ) : ℝ :=
  ‖act (U A ε x a) v‖
def level (A : Path n) (ε a : ℝ) (v : Vec n) (x : ℝ) : ℝ :=
  ε * Real.log (radius A ε a v x)
def direction (A : Path n) (ε a : ℝ) (v : Vec n) (x : ℝ) : Vec n :=
  unit (act (U A ε x a) v)

def firstZero (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ Ioc a b ∧ f x = 0 ∧ ∀ y ∈ Ioo a x, f y < 0
def firstReturn (A : Path n) (ε a b : ℝ) (v : Vec n) (x : ℝ) : Prop :=
  x ∈ Ioc a b ∧ radius A ε a v x = 1 ∧ ∀ y ∈ Ioo a x, radius A ε a v y < 1

def positiveTime (ε : ℝ) : Prop := 0 < ε ∧ ε < 1
def nearZero (P : ℝ → Prop) : Prop := ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε

def polyOn (p : ℕ) (a b : ℝ) (A : Path n) : Prop :=
  ∀ i j, ∃ P : Polynomial ℂ, P.natDegree ≤ p ∧ ∀ x ∈ Ioo a b, A x i j = P.eval (x : ℂ)

def fixedPolynomial (F : ℝ → Path n) (a b : ℝ) : Prop :=
  ∃ P : Fin n → Fin n → Polynomial ℝ, nearZero fun ε =>
    ∀ x ∈ Icc a b, ∀ i j, F ε x i j = ((P i j).eval x : ℝ)

def irreducible (A : Path n) (a b : ℝ) : Prop :=
  ∀ W : Submodule ℂ (Vec n), (∀ x ∈ Icc a b, ∀ v ∈ W, act (A x) v ∈ W) →
    W = ⊥ ∨ W = ⊤

def radial (A : Mat n) (κ : ℝ) : Prop :=
  ∀ v : Vec n, κ * ‖v‖ ^ 2 ≤ (∑ i, conj (v i) * (act A v) i).re

/-- Every use of a coordinate logarithm at zero is interpreted in the extended reals. -/
def logWeight (ε r : ℝ) : EReal :=
  if r = 0 then ⊥ else (↑(ε * Real.log r) : EReal)

def finiteError (x : EReal) (y h : ℝ) : Prop :=
  ∃ z : ℝ, x = (z : EReal) ∧ |z-y| ≤ h

end Crossing
