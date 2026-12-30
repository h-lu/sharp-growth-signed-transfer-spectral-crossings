module

public import Proofs.PolynomialPredicates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

namespace Algebraic
open OAI.Release061 OAI.Release061.SignElimination
variable {Ω ι κ : Type} {c : Ω → ι → ℝ}

def value (c : Ω → ι → ℝ) (z : Ω → ℂ) :=
  scalar c (fun x => (z x).re) ∧ scalar c (fun x => (z x).im)

def array (c : Ω → ι → ℝ) (F : Ω → Mat n) :=
  ∀ i j, value c (fun x => F x i j)

namespace value
variable {u v : Ω → ℂ}

theorem const (z : ℂ) : value c (fun _ => z) := ⟨scalar.const _,scalar.const _⟩

theorem mul (hu : value c u) (hv : value c v) : value c (fun x => u x*v x) := by
  simp only [value,Complex.mul_re,Complex.mul_im]
  exact ⟨(hu.1.mul hv.1).sub (hu.2.mul hv.2),(hu.1.mul hv.2).add (hu.2.mul hv.1)⟩

theorem sum [Fintype κ] (u : Ω → κ → ℂ) (h : ∀ i, value c (fun x => u x i)) :
    value c (fun x => ∑ i, u x i) := by
  simp only [value,Complex.re_sum,Complex.im_sum]
  exact ⟨scalar.sum _ (fun i => (h i).1),scalar.sum _ (fun i => (h i).2)⟩

theorem norm_sq (hu : value c u) : scalar c (fun x => ‖u x‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact (hu.1.mul hu.1).add (hu.2.mul hu.2)

theorem eq (hu : value c u) (hv : value c v) : test c (fun x => u x = v x) :=
  ((hu.1.eq hv.1).and (hu.2.eq hv.2)).congr fun _ => Complex.ext_iff.symm

end value

namespace array
variable {U V : Ω → Mat n}

theorem read (c : Ω → ι → ℝ) (n : ℕ) :
    array (more c (Slot n)) (fun z => readMat z.2) :=
  fun i j => ⟨scalar.arg _ (i,j,false),scalar.arg _ (i,j,true)⟩

theorem self (n : ℕ) : array (coordinates (n := n)) id :=
  fun i j => ⟨scalar.coord _ (i,j,false),scalar.coord _ (i,j,true)⟩

theorem lift (h : array c U) (κ : Type) : array (more c κ) (fun z => U z.1) :=
  fun i j => ⟨(h i j).1.lift _,(h i j).2.lift _⟩

theorem mul (hu : array c U) (hv : array c V) : array c (fun x => U x*V x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact value.sum _ fun k => (hu i k).mul (hv k j)

theorem eq_const (h : array c U) (M : Mat n) : test c (fun x => U x = M) := by
  have hh : test c (fun x => ∀ i j, U x i j = M i j) := by
    apply test.all
    intro i
    apply test.all
    exact fun j => (h i j).eq (value.const _)
  exact hh.congr fun x => ⟨fun hx => Matrix.ext hx,fun hx => by simp [hx]⟩

theorem coord (h : array c U) (s : Slot n) : scalar c (fun x => coordinates (U x) s) := by
  rcases s with ⟨i,j,b⟩
  cases b
  · exact (h i j).1
  exact (h i j).2

theorem in_box (h : array c U) (H : ℝ) : test c (fun x => box H (U x)) := by
  unfold box
  apply test.all
  intro s
  exact (((scalar.const (-H)).le (h.coord s)).and ((h.coord s).le (scalar.const H))).congr
    (fun _ => abs_le.symm)

end array
end Algebraic
end Crossing
