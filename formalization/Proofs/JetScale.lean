module

public import Proofs.ExponentialScale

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

def grows (S : ExpScale ι) (d : ℕ) (x : ι → ℝ) (f : ι → ℝ → E) :=
  (∀ᶠ z in S.along, ContDiffAt ℝ d (f z) (x z)) ∧
  ∀ j ≤ d, S.moderate (fun z => iteratedDeriv j (f z) (x z))

def rapid (S : ExpScale ι) (d : ℕ) (x : ι → ℝ) (f : ι → ℝ → E) :=
  (∀ᶠ z in S.along, ContDiffAt ℝ d (f z) (x z)) ∧
  ∀ j ≤ d, S.fast (fun z => iteratedDeriv j (f z) (x z))

theorem grows.smooth (h : S.grows d x f) (hj : j ≤ d) :
    ∀ᶠ z in S.along, ContDiffAt ℝ j (f z) (x z) :=
  h.1.mono fun _ hz => hz.of_le (by exact_mod_cast hj)

theorem grows.value (h : S.grows d x f) : S.moderate (fun z => f z (x z)) := by
  simpa only [iteratedDeriv_zero] using h.2 0 (Nat.zero_le _)

theorem grows.derivative (h : S.grows d x f) (hd : 1 ≤ d) :
    S.moderate (fun z => deriv (f z) (x z)) := by
  simpa only [iteratedDeriv_one] using h.2 1 hd

theorem grows.one (hc : ∀ᶠ z in S.along, ContDiffAt ℝ 1 (f z) (x z))
    (hv : S.moderate (fun z => f z (x z))) (hd : S.moderate (fun z => deriv (f z) (x z))) :
    S.grows 1 x f := by
  refine ⟨hc,?_⟩
  intro j hj
  interval_cases j
  · simpa only [iteratedDeriv_zero] using hv
  simpa only [iteratedDeriv_one] using hd

theorem grows.const {u : ι → E} (x : ι → ℝ) (d : ℕ) (h : S.moderate u) :
    S.grows d x (fun z _ => u z) := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  intro j _
  by_cases hj : j = 0
  · simp only [hj,iteratedDeriv_zero];exact h
  simp only [iteratedDeriv_const,hj,ite_false]
  exact S.constant _

theorem grows.add (hf : S.grows d x f) (hg : S.grows d x g) :
    S.grows d x (fun z t => f z t + g z t) := by
  refine ⟨(hf.1.and hg.1).mono fun _ h => h.1.add h.2,?_⟩
  intro j hj
  apply ((hf.2 _ hj).add (hg.2 _ hj)).congr
  filter_upwards [hf.smooth hj,hg.smooth hj] with z h₁ h₂
  exact (iteratedDeriv_fun_add h₁ h₂).symm

theorem grows.sub (hf : S.grows d x f) (hg : S.grows d x g) :
    S.grows d x (fun z t => f z t - g z t) := by
  refine ⟨(hf.1.and hg.1).mono fun _ h => h.1.sub h.2,?_⟩
  intro j hj
  apply ((hf.2 _ hj).sub (hg.2 _ hj)).congr
  filter_upwards [hf.smooth hj,hg.smooth hj] with z h₁ h₂
  exact (iteratedDeriv_fun_sub h₁ h₂).symm

theorem grows.mul (hu : S.grows d x u) (hv : S.grows d x v) :
    S.grows d x (fun z t => u z t * v z t) := by
  refine ⟨(hu.1.and hv.1).mono fun _ h => h.1.mul h.2,?_⟩
  intro j hj
  let w (i : ℕ) (z : ι) := (j.choose i : R) * iteratedDeriv i (u z) (x z) *
    iteratedDeriv (j-i) (v z) (x z)
  have hw (i) (hi : i ∈ Finset.range (j+1)) : S.moderate (w i) :=
    ((S.constant (j.choose i : R)).mul (hu.2 i ((Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)).trans hj))).mul (hv.2 _ ((Nat.sub_le _ _).trans hj))
  apply (moderate.sum _ hw).congr
  filter_upwards [hu.smooth hj,hv.smooth hj] with z h₁ h₂
  exact (iteratedDeriv_fun_mul h₁ h₂).symm

theorem grows.pow (hu : S.grows d x u) (k : ℕ) : S.grows d x (fun z t => u z t ^ k) := by
  induction k with
  | zero => simp only [pow_zero];exact grows.const _ _ (S.constant _)
  | succ k ih => simp only [pow_succ];exact ih.mul hu

theorem grows.prod {κ : Type} {u : κ → ι → ℝ → ℝ} (s : Finset κ)
    (hu : ∀ i ∈ s, S.grows d x (u i)) : S.grows d x (fun z t => ∏ i ∈ s, u i z t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty];exact grows.const _ _ (S.constant _)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self ..)).mul (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem grows.smul_one (ha : S.grows 1 x a) (hf : S.grows 1 x f) :
    S.grows 1 x (fun z t => a z t • f z t) := by
  refine grows.one ?_ (ha.value.smul hf.value) ?_
  · filter_upwards [ha.1,hf.1] with z h₁ h₂
    exact h₁.smul h₂
  apply ((ha.value.smul (hf.derivative le_rfl)).add ((ha.derivative le_rfl).smul hf.value)).congr
  filter_upwards [ha.1,hf.1] with z h₁ h₂
  exact (deriv_fun_smul (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))).symm

end ExpScale
end Crossing

