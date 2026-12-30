module

public import Proofs.KatoBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
open Volterra
variable {n : ℕ} {ι : Type} [DecidableEq ι] {J : Finset ι}
  {Q : ι → Mat n → Mat n} {i j : ι} {a b c g x t M L F K M₂ : ℝ}
  {S : Set (Mat n)} {A P B : Path n} {Y X : Mat n}


variable {D : ι → Mat n} {H : Mat n → Prop}

def rebase (J : Finset ι) (Q : ι → Mat n → Mat n) (D : ι → Mat n)
    (X Y : Mat n) : Mat n := ∑ i ∈ J, Q i Y * X * D i

def compatible (J : Finset ι) (Q : ι → Mat n → Mat n) (D : ι → Mat n) (Y X : Mat n) : Prop :=
  ∀ i ∈ J, Q i Y * X = X * D i

def orthogonal (J : Finset ι) (D : ι → Mat n) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, D i * D j = if i = j then D i else 0

theorem rebase_compatible (hq : splitting J Q Y) (hd : orthogonal J D) (X : Mat n) :
    compatible J Q D Y (rebase J Q D X Y) := by
  intro i hi
  rw [rebase,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc,← mul_assoc,hq.2.2 i hi j hj,mul_assoc (Q j Y * X),hd j hj i hi]
  by_cases h : i = j
  · subst j; simp
  simp [h,Ne.symm h]

theorem rebase_self (hq : splitting J Q Y) (h : compatible J Q D Y X) :
    rebase J Q D X Y = X := by
  calc
    _ = ∑ i ∈ J, Q i Y * X := Finset.sum_congr rfl fun i hi => by
      rw [mul_assoc,← h i hi,← mul_assoc,hq.2.2 i hi i hi,ite_eq_left rfl]
    _ = X := by rw [← Finset.sum_mul,hq.2.1,one_mul]

theorem rebase_cont (hq : splitting J Q Y) (X : Mat n) :
    ContinuousAt (rebase J Q D X) Y :=
  (ContDiffAt.sum (n := 2) (s := J) (f := fun i Z => Q i Z * X * D i)
    fun i hi => ((hq.1 i hi).mul contDiffAt_const).mul contDiffAt_const).continuousAt

theorem inv_cont {f : Mat n → Mat n} (h : ContinuousAt f Y) (hd : (f Y).det ≠ 0) :
    ContinuousAt (fun Z => (f Z)⁻¹) Y := by
  have hh := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hi : ContinuousAt Ring.inverse (f Y) :=
    (contDiffAt_ringInverse (n := 1) ℝ hh.unit).continuousAt
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact hi.comp h

theorem uniform_seeds (hs : IsCompact S) (hq : ∀ Y ∈ S, splitting J Q Y)
    (hd : orthogonal J D)
    (hX : ∀ Y ∈ S, ∃ X, compatible J Q D Y X ∧ X.det ≠ 0 ∧ H X)
    (hh : ∀ Y ∈ S, ∀ X, H X → H (rebase J Q D X Y)) :
    ∃ F > (0:ℝ), ∀ Y ∈ S, ∃ X, compatible J Q D Y X ∧ X.det ≠ 0 ∧ H X ∧
      ‖X‖ ≤ F ∧ ‖X⁻¹‖ ≤ F := by
  let p := fun T : Set (Mat n) => ∃ F > (0:ℝ), ∀ Y ∈ T, ∃ X,
    compatible J Q D Y X ∧ X.det ≠ 0 ∧ H X ∧ ‖X‖ ≤ F ∧ ‖X⁻¹‖ ≤ F
  apply hs.induction_on (p := p)
  · exact ⟨1,one_pos,fun _ h => (notMem_empty _ h).elim⟩
  · rintro T V h ⟨F,hF,h⟩
    exact ⟨F,hF,fun _ hx => h _ (‹T ⊆ V› hx)⟩
  · rintro T V ⟨F,hF,h⟩ ⟨K,hK,h'⟩
    refine ⟨max F K, lt_max_of_lt_left hF,?_⟩
    rintro Y (hy|hy)
    · obtain ⟨X,h₁,h₂,h₃,h₄,h₅⟩ := h _ hy
      exact ⟨X,h₁,h₂,h₃,le_max_of_le_left h₄,le_max_of_le_left h₅⟩
    obtain ⟨X,h₁,h₂,h₃,h₄,h₅⟩ := h' _ hy
    exact ⟨X,h₁,h₂,h₃,le_max_of_le_right h₄,le_max_of_le_right h₅⟩
  intro Y hy
  obtain ⟨X,h,hdet,hgood⟩ := hX _ hy
  let f := rebase J Q D X
  have h₁ : ContinuousAt f Y := rebase_cont (hq Y hy) X
  have he : f Y = X := rebase_self (hq _ hy) h
  have hu : IsUnit (f Y) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rwa [he]))
  let F := max ‖X‖ ‖X⁻¹‖ + 1
  let T := {Z | Z ∈ S ∧ IsUnit (f Z) ∧ ‖f Z‖ < F ∧ ‖(f Z)⁻¹‖ < F}
  have ht : T ∈ 𝓝[S] Y := by
    have h₂ := inv_cont h₁ (by rwa [he])
    have h₃ : ‖f Y‖ < F := by rw [he];exact lt_add_of_le_of_pos (le_max_left ..) one_pos
    have h₄ : ‖(f Y)⁻¹‖ < F := by rw [he];exact lt_add_of_le_of_pos (le_max_right ..) one_pos
    exact inter_mem_nhdsWithin _ ((h₁.eventually (Units.isOpen.eventually_mem hu)).and
      ((h₁.norm.eventually (gt_mem_nhds h₃)).and (h₂.norm.eventually (gt_mem_nhds h₄))))
  refine ⟨T,ht,F,by unfold F; positivity,?_⟩
  rintro Z ⟨hz,hu',hl,hr⟩
  exact ⟨f Z,rebase_compatible (hq Z hz) hd X,
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu'),hh Z hz X hgood,hl.le,hr.le⟩

end Spectral
end Crossing

