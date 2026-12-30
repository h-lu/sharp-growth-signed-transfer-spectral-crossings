module

public import Proofs.SomeConjugate

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Coupling
variable {J D B S : RMat n} {i j p q : Fin n} {γ : ℕ → ℝ}

section
variable {𝕂 ι : Type} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
  {F L : RMat n → Matrix ι ι 𝕂}

theorem locus {f : RMat n → 𝕂} (hf : AnalyticOnNhd ℝ f univ) (h : f S ≠ 0) :
    IsOpen {B | f B ≠ 0} ∧ Dense {B | f B ≠ 0} := by
  refine ⟨isOpen_ne_fun (continuousOn_univ.mp hf.continuousOn) continuous_const,
    dense_iff_inter_open.mpr ?_⟩
  rintro U ho ⟨z,hz⟩
  by_contra hn
  have he : f =ᶠ[𝓝 z] fun _ => 0 := Eventually.mono (ho.mem_nhds hz) fun w hw =>
    Classical.byContradiction fun hnz => hn ⟨w,hw,hnz⟩
  exact h (congrFun (hf.eq_of_eventuallyEq analyticOnNhd_const he) S)

def entries (F : RMat n → Matrix ι ι 𝕂) :=
  ∀ i j, AnalyticOnNhd ℝ (fun S => F S i j) univ

theorem entries.det (hf : entries F) :
    AnalyticOnNhd ℝ (fun S => (F S).det) univ := by
  intro z hz
  simp only [det_apply']
  apply Finset.analyticAt_fun_sum
  intro e _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hf _ _ z hz)

omit [DecidableEq ι] in
theorem entries.mul (hf : entries F) (hl : entries L) :
    entries (fun S => F S * L S) := by
  intro i j z hz
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun p _ => (hf i p z hz).mul (hl p j z hz)

omit [Fintype ι] [DecidableEq ι] in
theorem entries.const (D : Matrix ι ι 𝕂) : entries (n := n) (fun _ => D) :=
  fun _ _ => analyticOnNhd_const

end

theorem entries.self (n : ℕ) : entries (fun S : RMat n => S) :=
  fun i j z _ => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).analyticAt z

theorem entries.cx (n : ℕ) : entries (Crossing.cx (n := n)) := by
  intro i j S hS
  exact Complex.ofRealCLM.analyticAt (S i j) |>.comp (f := fun T : RMat n => T i j) (entries.self n i j S hS)

theorem entries.adj (n : ℕ) : entries (fun S : RMat n => S.adjugate) := by
  intro i j
  simp only [adjugate_apply]
  apply entries.det
  intro p q
  simp only [updateRow_apply]
  by_cases h : p = j
  · simp only [ite_eq_left h]; exact analyticOnNhd_const
  simp only [ite_eq_right h]
  exact entries.self _ _ _


def test (D : RMat n) (i j : Fin n) (S : RMat n) :=
  if i = j then S.det else (S.adjugate * D * S) i j

theorem test_open (hd : nonScalar D) (i j : Fin n) :
    IsOpen {S | test D i j S ≠ 0} ∧ Dense {S | test D i j S ≠ 0} := by
  by_cases h : i = j
  · simp only [test,ite_eq_left h]
    exact locus (S := 1) (entries.self n).det (by simp)
  simp only [test,ite_eq_right h]
  obtain ⟨S,_,hne⟩ := target_off hd h
  refine locus (S := S) (((entries.adj n).mul (entries.const D)).mul (entries.self n) i j) ?_
  rw [inv_def,smul_mul_assoc,smul_mul_assoc,Matrix.smul_apply] at hne
  intro he
  apply hne
  rw [he,smul_zero]

theorem all_off [NeZero n] (hd : nonScalar D) :
    ∃ S : RMat n, S.det ≠ 0 ∧ ∀ i j, i ≠ j → (S⁻¹ * D * S) i j ≠ 0 := by
  let f := fun p : Fin n × Fin n => {S | test D p.1 p.2 S ≠ 0}
  have h : Dense (⋂ p, f p) := dense_iInter_of_isOpen (fun p => (test_open hd _ _).1)
    (fun p => (test_open hd _ _).2)
  obtain ⟨S,hS⟩ := h.nonempty
  have hh (i j : Fin n) : test D i j S ≠ 0 := mem_iInter.mp hS (i,j)
  have he : S.det ≠ 0 := by simpa [test] using hh 0 0
  refine ⟨S,he,fun i j hij => ?_⟩
  rw [inv_def,Ring.inverse_eq_inv,smul_mul_assoc,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero he) (by simpa [test,hij] using hh i j)

end Coupling
end Crossing
