module

public import Proofs.LeftFactor

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Real
variable {ι E F R : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedRing R]

/-- The rate is measured at the same parameter on every factor. -/
structure ExpScale (ι : Type) where
  along : Filter ι
  size : ι → ℝ
  one : ∀ᶠ z in along, 1 ≤ size z

namespace ExpScale

variable {S : ExpScale ι} {f g : ι → E} {a : ι → ℝ} {u v : ι → R} {K C : ℝ}

def moderate (S : ExpScale ι) (f : ι → E) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ z in S.along, ‖f z‖ ≤ exp (C * S.size z)

def fast (S : ExpScale ι) (f : ι → E) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ z in S.along, ‖f z‖ ≤ exp (-c * (S.size z)^2)

theorem moderate.mono {h : ι → F} (hf : S.moderate f) (hh : ∀ᶠ z in S.along, ‖h z‖ ≤ ‖f z‖) :
    S.moderate h := by
  obtain ⟨c,hc,hc'⟩ := hf
  exact ⟨c,hc,by filter_upwards [hh,hc'] with z hz ht;exact hz.trans ht⟩

theorem moderate.congr (hf : S.moderate f) (hh : f =ᶠ[S.along] g) : S.moderate g :=
  hf.mono (hh.mono fun _ he => (congrArg norm he.symm).le)

theorem moderate.of_le (h : ∀ᶠ z in S.along, ‖f z‖ ≤ K * S.size z) : S.moderate f := by
  refine ⟨|K|+1,by positivity,?_⟩
  filter_upwards [S.one,h] with z hz h'
  exact h'.trans ((mul_le_mul_of_nonneg_right (by linarith [le_abs_self K] : K ≤ |K| + 1)
    (zero_le_one.trans hz)).trans (le_exp_above _))

theorem moderate.bounded (h : ∀ᶠ z in S.along, ‖f z‖ ≤ K) : S.moderate f := by
  apply of_le (K := K)
  filter_upwards [S.one,h] with z hz h'
  exact h'.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h') hz)

theorem constant (S : ExpScale ι) (v : E) : S.moderate (fun _ => v) :=
  moderate.bounded (K := ‖v‖) (Eventually.of_forall fun _ => le_rfl)

theorem moderate.add (hf : S.moderate f) (hg : S.moderate g) :
    S.moderate (fun z => f z + g z) := by
  obtain ⟨b,hb,hb'⟩ := hf
  obtain ⟨c,hc,hc'⟩ := hg
  refine ⟨max b c + 1,by positivity,?_⟩
  filter_upwards [S.one,hb',hc'] with z hz hf hg
  have hp := zero_le_one.trans hz
  have h₁ := hf.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left b c) hp))
  have h₂ := hg.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right b c) hp))
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [add_mul,one_mul,exp_add,← mul_two]
  exact mul_le_mul_of_nonneg_left ((by linarith : 2 ≤ S.size z + 1).trans (add_one_le_exp _)) (exp_pos _).le

theorem moderate.neg (hf : S.moderate f) : S.moderate (fun z => -f z) :=
  hf.mono (Eventually.of_forall fun _ => (norm_neg _).le)

theorem moderate.sub (hf : S.moderate f) (hg : S.moderate g) :
    S.moderate (fun z => f z - g z) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem moderate.product {g : ι → F} {H : Type} [NormedAddCommGroup H] {h : ι → H}
    (hf : S.moderate f) (hg : S.moderate g)
    (hh : ∀ᶠ z in S.along, ‖h z‖ ≤ ‖f z‖ * ‖g z‖) : S.moderate h := by
  obtain ⟨b,hb,hb'⟩ := hf
  obtain ⟨c,hc,hc'⟩ := hg
  refine ⟨b+c,by positivity,?_⟩
  filter_upwards [hb',hc',hh] with z h₁ h₂ h₃
  rw [add_mul,exp_add]
  exact h₃.trans (mul_le_mul h₁ h₂ (norm_nonneg _) (exp_pos _).le)

theorem moderate.mul (hu : S.moderate u) (hv : S.moderate v) :
    S.moderate (fun z => u z * v z) :=
  hu.product hv (Eventually.of_forall fun _ => norm_mul_le ..)

theorem moderate.smul [NormedSpace ℝ E] (ha : S.moderate a) (hf : S.moderate f) :
    S.moderate (fun z => a z • f z) :=
  ha.product hf (Eventually.of_forall fun _ => (norm_smul ..).le)

theorem moderate.pow (hu : S.moderate u) (n : ℕ) :
    S.moderate (fun z => u z ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact S.constant _
  | succ n ih => simp only [pow_succ];exact ih.mul hu

theorem moderate.sum {κ : Type} {f : κ → ι → E} (s : Finset κ)
    (h : ∀ i ∈ s, S.moderate (f i)) : S.moderate (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using S.constant (0:E)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end ExpScale
end Crossing

