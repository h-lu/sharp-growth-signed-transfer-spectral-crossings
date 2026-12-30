module

public import Proofs.Orbit
public import Proofs.Binet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ}

def oneIndex (n : ℕ) : Fin n ≃ Index n 1 where
  toFun i := OrderEmbedding.ofStrictMono (fun _ => i) (by
    intro x y h; exact False.elim (h.ne (Subsingleton.elim x y)))
  invFun I := I 0
  left_inv _ := rfl
  right_inv I := by
    ext i : 1
    rw [Subsingleton.elim i 0]
    rfl

def wedgeOne (n : ℕ) : Mat n ≃L[ℂ] Compound n 1 :=
  (Matrix.reindexAlgEquiv ℂ ℂ (oneIndex n)).toLinearEquiv.toContinuousLinearEquiv

theorem wedge_one_eq (A : Mat n) : wedge 1 A = wedgeOne n A := by
  ext I J
  exact Matrix.det_fin_one (A.submatrix I J)

@[simp] theorem wedgeOne_norm (A : Mat n) : ‖wedgeOne n A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ (oneIndex n)) A

@[simp] theorem vol_first (A : Mat n) : vol 1 A = ‖A‖ := by
  rw [vol, wedge_one_eq, wedgeOne_norm]

theorem deriv_wedgeOne (f : ℂ → Mat n) :
    deriv (wedgeOne n ∘ f) = wedgeOne n ∘ deriv f := by
  funext z
  by_cases h : DifferentiableAt ℂ f z
  · exact ((wedgeOne n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z h.hasDerivAt).deriv
  · have h' := mt (wedgeOne n).comp_differentiableAt_iff.mp h
    rw [deriv_zero_of_not_differentiableAt h', Function.comp_apply,
      deriv_zero_of_not_differentiableAt h, map_zero]

theorem iterated_wedgeOne (f : ℂ → Mat n) (k : ℕ) :
    iteratedDeriv k (wedgeOne n ∘ f) = wedgeOne n ∘ iteratedDeriv k f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, deriv_wedgeOne, iteratedDeriv_succ]

theorem trunc_one_eq (P : Mesh) (A : Path n) (ε : ℝ) (N : ℕ) (x t : ℝ) :
    truncation P A ε 1 N x t = wedgeOne n (truncOne P A ε N x t) := by
  let f := fun ζ : ℂ => U (interp A (background P A) ζ) ε x t
  have h : family P A ε 1 x t = wedgeOne n ∘ f := funext fun ζ => wedge_one_eq (f ζ)
  rw [truncation, truncOne, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coefficient, h, iterated_wedgeOne, map_smul]
  rfl

theorem tail_first (P : Mesh) (A : Path n) (ε : ℝ) (N : ℕ) (x t : ℝ) :
    tailError P A ε 1 N x t = Real.exp (-S A 1 x t / ε) *
      ‖U A ε x t - truncOne P A ε N x t‖ := by
  rw [tailError, wedge_one_eq, trunc_one_eq, ← map_sub, wedgeOne_norm]


def liftOne (v : Vec n) : Exterior n 1 :=
  WithLp.toLp 2 (fun I => v (I 0))

@[simp] theorem liftOne_norm (v : Vec n) : ‖liftOne v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← (oneIndex n).sum_comp]
  rfl

theorem liftOne_sub (v w : Vec n) : liftOne v - liftOne w = liftOne (v-w) := rfl

theorem wedgeOne_act (A : Mat n) (v : Vec n) :
    act (wedgeOne n A) (liftOne v) = liftOne (act A v) := by
  ext I : 1
  exact (Equiv.sum_comp (oneIndex n).symm (fun i => A (I 0) i * v i))

theorem degree_one_error {P : Mesh} {A : Path n} {ε a b K C d : ℝ}
    (h : degreesBound P A ε a b K C d) (hn : 1 ≤ n)
    {x t : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc t b) (v : Vec n) :
    ‖act (truncOne P A ε (longDegree C ε) x t) v - act (U A ε x t) v‖ ≤
      Real.exp (-K/ε) * ‖act (U A ε x t) v‖ := by
  have hh := (h 1 ⟨le_rfl,hn⟩ t ht x hx).2.2 (liftOne v)
  dsimp only at hh
  rw [trunc_one_eq, wedge_one_eq, wedgeOne_act, wedgeOne_act, liftOne_sub, liftOne_norm,
    liftOne_norm] at hh
  exact hh

namespace Support

theorem inputError {n : ℕ} (A : Path n) (ε x t : ℝ) (P : Mesh) (N : ℕ) (v vh : Vec n) :
    let T := truncOne P A ε N x t
    ‖Real.exp (-S A 1 x t/ε) • act T vh - normalized A ε x t v‖ ≤
      tailError P A ε 1 N x t * ‖v‖ + Real.exp (-S A 1 x t/ε) * ‖T‖ * ‖vh-v‖ := by
  let T := truncOne P A ε N x t
  let w := Real.exp (-S A 1 x t / ε)
  have hw : 0 < w := Real.exp_pos _
  dsimp only [normalized]
  rw [tail_first, ← smul_sub, norm_smul, Real.norm_of_nonneg hw.le]
  have h1 : ‖act T v - act (U A ε x t) v‖ ≤ ‖U A ε x t - T‖ * ‖v‖ := by
    rw [norm_sub_rev]
    simpa only [act, map_sub, LinearMap.sub_apply] using norm_act_le (U A ε x t - T) v
  have h2 := norm_act_sub_le T vh v
  have h3 := norm_sub_le_norm_sub_add_norm_sub (act T vh) (act T v) (act (U A ε x t) v)
  calc
    _ ≤ w * (‖T‖ * ‖vh-v‖ + ‖U A ε x t - T‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (h3.trans (add_le_add h2 h1)) hw.le
    _ = _ := by dsimp [T,w]; ring

end Support
end Crossing
