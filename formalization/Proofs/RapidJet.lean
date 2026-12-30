module

public import Proofs.RapidScale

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

theorem rapid.smooth (h : S.rapid d x f) (hj : j ≤ d) :
    ∀ᶠ z in S.along, ContDiffAt ℝ j (f z) (x z) :=
  h.1.mono fun _ hz => hz.of_le (by exact_mod_cast hj)

theorem rapid.value (h : S.rapid d x f) : S.fast (fun z => f z (x z)) := by
  simpa only [iteratedDeriv_zero] using h.2 0 (Nat.zero_le _)

theorem rapid.grows (h : S.rapid d x f) : S.grows d x f := ⟨h.1,fun j hj => (h.2 j hj).slow⟩

theorem rapid.zero (S : ExpScale ι) (d : ℕ) (x : ι → ℝ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : S.rapid d x (fun _ _ => (0:E)) := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  intro j _
  simpa only [iteratedDeriv_const,ite_self] using fast.zero S E

theorem rapid.add (hf : S.rapid d x f) (hd : S.diverges) (hg : S.rapid d x g) :
    S.rapid d x (fun z t => f z t + g z t) := by
  refine ⟨(hf.1.and hg.1).mono fun _ h => h.1.add h.2,?_⟩
  intro j hj
  apply ((hf.2 _ hj).add hd (hg.2 _ hj)).congr
  filter_upwards [hf.smooth hj,hg.smooth hj] with z h₁ h₂
  exact (iteratedDeriv_fun_add h₁ h₂).symm

theorem rapid.neg (hf : S.rapid d x f) : S.rapid d x (fun z t => -f z t) := by
  refine ⟨hf.1.mono fun _ h => h.neg,?_⟩
  intro j hj
  simpa only [iteratedDeriv_fun_neg] using (hf.2 _ hj).neg

theorem rapid.mul (hu : S.rapid d x u) (hd : S.diverges) (hv : S.grows d x v) :
    S.rapid d x (fun z t => u z t * v z t) := by
  refine ⟨(hu.1.and hv.1).mono fun _ h => h.1.mul h.2,?_⟩
  intro j hj
  let w (i : ℕ) (z : ι) := (j.choose i : R) * iteratedDeriv i (u z) (x z) *
    iteratedDeriv (j-i) (v z) (x z)
  have hw (i) (hi : i ∈ Finset.range (j+1)) : S.fast (w i) :=
    ((S.constant (j.choose i : R)).mul_fast hd (hu.2 i ((Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)).trans hj))).mul hd (hv.2 _ ((Nat.sub_le _ _).trans hj))
  apply (fast.sum hd _ hw).congr
  filter_upwards [hu.smooth hj,hv.smooth hj] with z h₁ h₂
  exact (iteratedDeriv_fun_mul h₁ h₂).symm

theorem grows.mul_rapid (hu : S.grows d x u) (hd : S.diverges) (hv : S.rapid d x v) :
    S.rapid d x (fun z t => u z t * v z t) := by
  refine ⟨(hu.1.and hv.1).mono fun _ h => h.1.mul h.2,?_⟩
  intro j hj
  let w (i : ℕ) (z : ι) := (j.choose i : R) * iteratedDeriv i (u z) (x z) *
    iteratedDeriv (j-i) (v z) (x z)
  have hw (i) (hi : i ∈ Finset.range (j+1)) : S.fast (w i) :=
    ((S.constant (j.choose i : R)).mul (hu.2 i ((Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)).trans hj))).mul_fast hd (hv.2 _ ((Nat.sub_le _ _).trans hj))
  apply (fast.sum hd _ hw).congr
  filter_upwards [hu.smooth hj,hv.smooth hj] with z h₁ h₂
  exact (iteratedDeriv_fun_mul h₁ h₂).symm

def close (S : ExpScale ι) (d : ℕ) (x : ι → ℝ) (f g : ι → ℝ → E) :=
  S.grows d x g ∧ S.rapid d x (fun z t => f z t - g z t)

theorem grows.close (hf : S.grows d x f) : S.close d x f f :=
  ⟨hf,by simp only [sub_self];exact rapid.zero ..⟩

theorem close.grows (hf : S.close d x f g) : S.grows d x f := by
  simpa only [sub_add_cancel] using (hf.2.grows.add hf.1)

theorem close.mul {u' v' : ι → ℝ → R} (hu : S.close d x u u') (hd : S.diverges)
    (hv : S.close d x v v') : S.close d x (fun z t => u z t * v z t) (fun z t => u' z t * v' z t) := by
  refine ⟨hu.1.mul hv.1,?_⟩
  have h := (hu.2.mul hd hv.grows).add hd (hu.1.mul_rapid hd hv.2)
  simpa only [sub_mul,mul_sub,sub_add_sub_cancel] using h

theorem close.add {f' g' : ι → ℝ → E} (hf : S.close d x f f') (hd : S.diverges)
    (hg : S.close d x g g') : S.close d x (fun z t => f z t + g z t) (fun z t => f' z t + g' z t) := by
  refine ⟨hf.1.add hg.1,?_⟩
  simpa only [sub_add_sub_comm] using (hf.2.add hd hg.2)

theorem close.sum {κ : Type} {f g : κ → ι → ℝ → E} (hd : S.diverges) (s : Finset κ)
    (h : ∀ i ∈ s, S.close d x (f i) (g i)) :
    S.close d x (fun z t => ∑ i ∈ s, f i z t) (fun z t => ∑ i ∈ s, g i z t) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (grows.const _ _ (S.constant _)).close
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add hd (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem close.prod {κ : Type} {f g : κ → ι → ℝ → ℂ} (hd : S.diverges) (s : Finset κ)
    (h : ∀ i ∈ s, S.close d x (f i) (g i)) :
    S.close d x (fun z t => ∏ i ∈ s, f i z t) (fun z t => ∏ i ∈ s, g i z t) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact (grows.const _ _ (S.constant _)).close
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul hd (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end ExpScale
end Crossing

