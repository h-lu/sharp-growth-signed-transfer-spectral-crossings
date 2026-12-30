module

public import Proofs.ComposeJet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Real
variable {ι E F R : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedRing R]

namespace ExpScale
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAlgebra ℝ R]
  {S : ExpScale ι} {d j : ℕ} {x : ι → ℝ} {f g : ι → ℝ → E}
  {a : ι → ℝ → ℝ} {u v : ι → ℝ → R}

theorem linear_deriv (L : E →L[ℝ] F) {v : ℝ → E} {t : ℝ}
    (hv : ContDiffAt ℝ d v t) :
    iteratedDeriv d (fun y => L (v y)) t = L (iteratedDeriv d v t) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    have he : deriv (fun y => L (v y)) =ᶠ[𝓝 t] fun y => L (deriv v y) := by
      filter_upwards [hv.eventually (by simp)] with y hy
      exact (L.hasFDerivAt.comp_hasDerivAt y (hy.differentiableAt (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq d]
    exact ih (hv.derivWithin (by simp))

theorem grows.linear (h : S.grows d x f) (L : E →L[ℝ] F) :
    S.grows d x (fun z t => L (f z t)) := by
  refine ⟨h.1.mono fun _ hf => L.contDiff.contDiffAt.comp _ hf,?_⟩
  intro j hj
  apply (S.constant ‖L‖).product (h.2 _ hj)
  filter_upwards [h.smooth hj] with z hz
  rw [linear_deriv L hz,Real.norm_of_nonneg (norm_nonneg _)]
  exact L.le_opNorm _

theorem rapid.linear (h : S.rapid d x f) (hd : S.diverges) (L : E →L[ℝ] F) :
    S.rapid d x (fun z t => L (f z t)) := by
  refine ⟨h.1.mono fun _ hf => L.contDiff.contDiffAt.comp _ hf,?_⟩
  intro j hj
  apply (h.2 _ hj).product hd (S.constant ‖L‖)
  filter_upwards [h.smooth hj] with z hz
  rw [linear_deriv L hz,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact L.le_opNorm _

theorem close.linear (h : S.close d x f g) (hd : S.diverges) (L : E →L[ℝ] F) :
    S.close d x (fun z t => L (f z t)) (fun z t => L (g z t)) :=
  ⟨h.1.linear L,by simpa only [map_sub] using h.2.linear hd L⟩

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {f g : ι → ℝ → Matrix κ κ ℂ}

theorem close.entry (h : S.close d x f g) (hd : S.diverges) (i j : κ) :
    S.close d x (fun z t => f z t i j) (fun z t => g z t i j) :=
  h.linear hd (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

theorem close.matrix (hd : S.diverges) (h : ∀ i j, S.close d x (fun z t => f z t i j)
    (fun z t => g z t i j)) : S.close d x f g := by
  have hu (i j : κ) := (h i j).linear hd
    (Matrix.singleLinearMap (α := ℂ) ℝ i j).toContinuousLinearMap
  have he (f : ι → ℝ → Matrix κ κ ℂ) :
      f = (fun z t => ∑ i, ∑ j, Matrix.single i j (f z t i j)) :=
    funext fun z => funext fun t => Matrix.matrix_eq_sum_single _
  rw [he f,he g]
  exact close.sum hd _ fun i _ => close.sum hd _ fun j _ => hu i j

theorem close.det (hd : S.diverges) (h : S.close d x f g) :
    S.close d x (fun z t => (f z t).det) (fun z t => (g z t).det) := by
  simp only [Matrix.det_apply']
  refine close.sum hd _ fun σ _ => ?_
  apply (grows.const _ _ (S.constant ((Equiv.Perm.sign σ : ℤ) : ℂ))).close.mul hd
  exact close.prod hd _ fun i _ => h.entry hd _ _

end

theorem close.compound {n : ℕ} {f g : ι → ℝ → Mat n} (h : S.close d x f g)
    (hd : S.diverges) (j : ℕ) :
    S.close d x (fun z t => wedge j (f z t)) (fun z t => wedge j (g z t)) := by
  apply close.matrix hd
  intro I J
  apply close.det (f := fun z t => (f z t).submatrix I J)
    (g := fun z t => (g z t).submatrix I J) hd
  exact close.matrix hd fun i k => h.entry hd (I i) (J k)

end ExpScale
end Crossing

