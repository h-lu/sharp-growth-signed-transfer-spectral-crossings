module

public import Crossing.Growth

/-! Support definitions for §3. Resolvent moments are given by the algebraic
formula on the right of (3.1). No choice of a Jordan basis is required. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
variable {n : ℕ}

def paired (B Y : Mat n) (h : ℝ) : Prop :=
  ∃ u v : Fin n → ℂ, Finset.univ.val.map u = roots B ∧ Finset.univ.val.map v = roots Y ∧
    ∀ i, ‖u i - v i‖ ≤ h

def away (B : Mat n) (z : ℂ) (h : ℝ) : Prop := ∀ w ∈ roots B, h ≤ ‖z-w‖
def resolvent (B : Mat n) (z : ℂ) := (z • (1 : Mat n) - B)⁻¹

/-- Q is 1 at z and has every other root with its multiplicity.
I − (I − Q(Y))ⁿ selects the entire generalized z-space. -/
def rootProjector (Y : Mat n) (z : ℂ) : Mat n :=
  let Q := ((roots Y).toList.map fun w =>
    if w = z then (1 : Mat n) else (z-w)⁻¹ • (Y - w • (1 : Mat n))).prod
  1 - (1-Q)^n

def inRegion (Y : Mat n) (V : Set ℂ) : Multiset ℂ :=
  open Classical in (roots Y).filter (· ∈ V)

def projector (Y : Mat n) (V : Set ℂ) := ∑ z ∈ (inRegion Y V).toFinset, rootProjector Y z

def disks (B : Mat n) (r : ℝ) : Set ℂ := {z | ∃ w ∈ roots B, ‖z-w‖ < r}

def regularRadius (B : Mat n) (r : ℝ) : Prop :=
  (∀ u ∈ roots B, ∀ v ∈ roots B, u ≠ v → ‖u-v‖ ≠ 2*r) ∧
  ∀ z : ℂ, ((roots B).toFinset.filter (fun w => ‖w-z‖ = r)).card ≤ 2

structure Contours (n : ℕ) where
  B : Mat n
  r : ℝ
  centers : Finset ℂ

namespace Contours
variable (D : Contours n)
def region (z : ℂ) := connectedComponentIn (disks D.B D.r) z

def proper (η : ℝ) : Prop :=
  η < D.r ∧ D.r < 2*η ∧ regularRadius D.B D.r ∧
    (∀ z ∈ D.centers, z ∈ roots D.B) ∧
    ∀ z ∈ roots D.B, ∃! w, w ∈ D.centers ∧ z ∈ D.region w

def allowed (Y : Mat n) (m : ℕ) (M ρ η : ℝ) : Prop :=
  ‖D.B‖ ≤ M ∧ diskCap m ρ D.B ∧ D.proper η ∧ ‖Y‖ ≤ M+1 ∧ paired D.B Y (η/4)

def P (Y : Mat n) (z : ℂ) := projector Y (D.region z)
def moment (Y : Mat n) (η : ℝ) (z : ℂ) (l : ℕ) : Mat n :=
  (η⁻¹ • (Y - z • (1 : Mat n)))^l * D.P Y z

abbrev Target := ↥D.centers × Fin n × Fin n

def J (Y : Mat n) (η : ℝ) : Matrix D.Target (Fin n) ℂ :=
  Matrix.of fun a j => D.moment Y η a.1.val a.2.1.val a.2.2 j

def Z : Matrix D.Target D.Target ℂ := Matrix.diagonal (fun i => i.1.val)

/-- Exposed arcs of each circle are traversed counterclockwise around its disk.
This also traces the inner boundaries of any holes in the union. The factor i
from dz cancels the i in 1/(2πi). -/
def arc (Y : Mat n) (η : ℝ) (z w : ℂ) (l : ℕ) (θ : ℝ) : Mat n :=
  let u := (D.r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let t := w + u
  open Classical in
  if ∀ v ∈ roots D.B, v ≠ w → D.r ≤ ‖t-v‖ then
    (u * ((t-z)/(η : ℂ))^l) • resolvent Y t
  else 0

def boundaryMoment (Y : Mat n) (η : ℝ) (z : ℂ) (l : ℕ) : Mat n :=
  (2*Real.pi)⁻¹ • ∑ w ∈ (inRegion D.B (D.region z)).toFinset,
    ∫ θ in (0 : ℝ)..2*Real.pi, D.arc Y η z w l θ

def momentBounds (Y : Mat n) (m : ℕ) (η C : ℝ) : Prop :=
  let J := D.J Y η
  (∀ z ∈ D.centers, (D.P Y z).rank = (inRegion Y (D.region z)).card ∧
    D.P Y z * D.P Y z = D.P Y z ∧ D.P Y z * Y = Y * D.P Y z) ∧
  (∑ z ∈ D.centers, D.P Y z) = 1 ∧ J.rank = n ∧
  D.Z * J = J * (∑ z ∈ D.centers, z • D.P Y z) ∧
  (∀ z ∈ D.centers, ∀ w ∈ D.centers, z ≠ w →
    (J * D.P Y z)ᴴ * (J * D.P Y w) = 0) ∧
  (∀ z ∈ D.centers, ∀ w ∈ D.centers, z ≠ w → D.P Y z * D.P Y w = 0) ∧
  ∀ v : Vec n, ‖v‖/C ≤ ‖act J v‖ ∧ ‖act J v‖ ≤ C/η^(m-1)*‖v‖ ∧
    ‖act J (act Y v) - act D.Z (act J v)‖ ≤ C*η*‖act J v‖
end Contours

/-- Fixed regions of analyticity of the coarse factors in (3.6). -/
structure Regions (n : ℕ) where
  count : ℕ
  region : Fin count → Set ℂ
  degree : Fin count → ℕ
  center : Mat n

namespace Regions
variable (G : Regions n)
def cluster (i : Fin G.count) (Y : Mat n) := inRegion Y (G.region i)
def mean (i : Fin G.count) (Y : Mat n) := (G.cluster i Y).sum / (G.degree i : ℂ)
def constantTerm (i : Fin G.count) (Y : Mat n) :=
  ((G.cluster i Y).map (fun w => G.mean i Y - w)).prod
def factor (i : Fin G.count) (Y : Mat n) : Polynomial ℂ :=
  ((G.cluster i Y).map (fun w => Polynomial.X - Polynomial.C w)).prod

def centred (i : Fin G.count) (Y : Mat n) : Polynomial ℂ :=
  ((G.cluster i Y).map (fun w => Polynomial.X + Polynomial.C (G.mean i Y - w))).prod

def coeff (i : Fin G.count) (l : ℕ) (Y : Mat n) := (G.centred i Y).coeff l

/-- The monic expansion (3.6) is about the mean root, with no term of degree k−1. -/
def expands (Y : Mat n) : Prop :=
  (∏ i, G.factor i Y) = Y.charpoly ∧ ∀ i, 2 ≤ G.degree i →
    let k := G.degree i
    G.coeff i 0 Y = G.constantTerm i Y ∧ G.coeff i (k-1) Y = 0 ∧
    ∀ z : ℂ, (G.factor i Y).eval z = (z-G.mean i Y)^k +
      (∑ l ∈ Finset.Ico 1 (k-1), G.coeff i l Y * (z-G.mean i Y)^l) + G.constantTerm i Y

def regularCoefficients (δ H : ℝ) : Prop :=
  ∀ i, ∀ f : Mat n → ℂ,
    (f = G.mean i ∨ f = G.constantTerm i ∨ ∃ l ≤ G.degree i, f = G.coeff i l) →
      AnalyticOnNhd ℂ f (Metric.ball G.center δ) ∧
      ∀ x ∈ Metric.ball G.center (δ/2), ∀ l ≤ 2, ‖iteratedFDeriv ℂ l f x‖ ≤ H

def spread (i : Fin G.count) (B : Mat n) : ℝ :=
  sSup {r : ℝ | ∃ w ∈ G.cluster i B, r = ‖w-G.mean i B‖}

def valid (m : ℕ) (δ : ℝ) : Prop :=
  G.count ≤ n ∧ (∀ i, IsOpen (G.region i) ∧ G.degree i ∈ Icc 1 m) ∧
  (∀ i j, i ≠ j → Disjoint (G.region i) (G.region j)) ∧
  ∀ Y ∈ Metric.ball G.center δ,
    (∀ z ∈ roots Y, ∃ i, z ∈ G.region i) ∧
    ∀ i, (G.cluster i Y).card = G.degree i

def density (m : ℕ) (A : Path n) (d a b x : ℝ) : ℝ :=
  ‖derivWithin A (Icc a b) x‖ / d^(m-1) +
  ∑ i : Fin G.count, if 2 ≤ G.degree i then
    let w := G.constantTerm i ∘ A
    ‖derivWithin w (Icc a b) x‖ / d^(G.degree i-1) /
      (d + ‖w x‖^(1/(G.degree i : ℝ))) else 0

def W (m : ℕ) (B : Mat n) (Y : Path n) (η a b x : ℝ) : ℝ :=
  ‖derivWithin Y (Icc a b) x‖ / η^(m-1) +
  ∑ i : Fin G.count, if 2 ≤ G.degree i then
    ‖derivWithin (G.constantTerm i ∘ Y) (Icc a b) x‖ / η^(G.degree i-1) /
      (G.spread i B + η) else 0

def control (D : Contours n) (m : ℕ) (Y : Path n) (δ η a b C r : ℝ) : Prop :=
  let I := Icc a b
  let J := fun t => D.J (Y t) η
  let w := G.W m D.B Y η a b
  IntervalIntegrable w volume a b ∧ (∫ x in a..b, w x) ≤ C*r ∧
  ContDiffOn ℝ 1 J I ∧
  ∀ x ∈ I, Y x ∈ Metric.ball G.center δ ∧ paired D.B (Y x) (η/4) ∧
    ∀ v : Vec n, ‖act (derivWithin J I x) v‖ ≤ C*w x*‖act (J x) v‖
/-- Relative determinant comparison away from the reference roots, (3.9). -/
def determinantControl (m : ℕ) (B : Mat n) (Y : Path n) (M η a b C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 2*M+2 → away B z (η/(32*n)) →
    let p := fun Z : Mat n => (z • (1 : Mat n) - Z).det
    ∀ x ∈ Icc a b, ‖p B‖ / 2 ≤ ‖p (Y x)‖ ∧
      ‖derivWithin (p ∘ Y) (Icc a b) x‖ ≤ C * G.W m B Y η a b x * ‖p B‖
end Regions

/-- Hermitian quadratic form and its use in the uniformly bounded metric. -/
def form (B : Mat n) (v : Vec n) : ℝ := (∑ i, conj (v i) * act B v i).re

def metricBounds (P : Mat n) (H : ℝ) : Prop := P.IsHermitian ∧
  ∀ v : Vec n, ‖v‖^2 ≤ form P v ∧ form P v ≤ H*‖v‖^2

def dissipative (B P : Mat n) : Prop := ∀ v : Vec n, form (Bᴴ * P + P * B) v ≤ 0

def metricChoice (Z Y P : Mat n) (h H : ℝ) (normal : Bool) : Prop :=
  ‖Y-Z‖ ≤ h ∧ metricBounds P H ∧ dissipative (Y - alpha Y 0 • (1 : Mat n)) P ∧
  (normal = true → Y * (P⁻¹ * Yᴴ * P) = (P⁻¹ * Yᴴ * P) * Y)

/-- Full or clipped cell exponentials act in reverse list order on a column. -/
def frozenProduct (P : Mesh) (A : Path n) (ε x t : ℝ) : Mat n :=
  ((List.range P.cells).reverse.map (fun i =>
    let len := max 0 (min x (P.cut (i+1)) - max t (P.cut i))
    NormedSpace.exp ((len/ε) • A (P.cut i)))).prod

def decomposable {j : ℕ} (X : Matrix (Fin n) (Fin j) ℂ) : Exterior n j :=
  WithLp.toLp 2 (fun I : Index n j => (X.submatrix I id).det)

def replaceColumn {j : ℕ} (F : Mat n) (X : Matrix (Fin n) (Fin j) ℂ) (r : Fin j) :
    Matrix (Fin n) (Fin j) ℂ :=
  Matrix.of fun i l => if l = r then (F * X) i l else X i l

def polynomialTaylor (A Q : Path n) (j N : ℕ) (ε x t : ℝ) : Compound n j :=
  ∑ k ∈ Finset.range (N+1), (k.factorial : ℂ)⁻¹ •
    iteratedDeriv k (fun ζ : ℂ => wedge j (U (interp A Q ζ) ε x t)) 0

end Crossing
