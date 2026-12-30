module

public import Proofs.ProfileScale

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

theorem profile_analytic (ξ : Fin k → ℝ) : AnalyticOnNhd ℝ (profile ξ) univ := by
  intro t _
  unfold profile
  fun_prop

theorem profile_nonneg (ξ : Fin k → ℝ) (t : ℝ) : 0 ≤ profile ξ t :=
  mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem profile_bound (k : ℕ) (M : ℝ) :
    ∃ K > (0:ℝ), ∀ ξ : Fin k → ℝ, (∀ i, |ξ i| ≤ M) → ∀ t : ℝ,
      ‖profile ξ t‖ ≤ K * Tail.shape t ∧ ‖deriv (profile ξ) t‖ ≤ K * Tail.shape t := by
  exact Tail.q_estimate (S := {ξ : Fin k → ℝ | ∀ i, |ξ i| ≤ M}) (f := Tail.polynomial)
    (Tail.q_polynomial (ξ := id) (M := M) (fun _ h => h))

namespace Passage
open Tail

def box (n k : ℕ) (M : ℝ) : Set (Passage n k) :=
  {P | ‖P.D‖ ≤ M ∧ ‖P.B‖ ≤ M ∧ (∀ i, |P.ξ i| ≤ M) ∧ |P.σ| ≤ M}

theorem box_mono (h : P ∈ box n k M) (hm : M ≤ B) : P ∈ box n k B :=
  ⟨h.1.trans hm,h.2.1.trans hm,fun i => (h.2.2.1 i).trans hm,h.2.2.2.trans hm⟩

theorem bounded.mem (h : P.bounded M g) (hs : P.σ = σ) : P ∈ box n k (max M |σ|) :=
  ⟨h.1.2.2.2.1.trans (le_max_left ..),h.2.1.trans (le_max_left ..),
    fun i => (h.2.2.1 i).trans (le_max_left ..),by rw [hs];exact le_max_right ..⟩

theorem bounded.ne (h : P.bounded M g) : NeZero n := ⟨h.1.1.dim_pos.ne'⟩

theorem qD (n k : ℕ) (M : ℝ) : (quadratic (box n k M)).grows 1 Prod.snd
    (fun z _ => cx z.1.D) :=
  q_const (S := box n k M) (f := fun P => cx P.D) (M := M) (fun P h => by rw [cx_norm];exact h.1)

theorem q_free {u : Passage n k → ℝ} (hu : ∀ P ∈ box n k M, |u P| ≤ C) :
    (quadratic (box n k M)).grows 1 Prod.snd
      (fun z t => z.1.free (u z.1 * t^2)) := by
  let S := quadratic (box n k M)
  have hv : S.moderate (fun z => z.1.free (u z.1 * z.2^2)) := by
    refine ⟨|C| * |M| + 1,by positivity,along.mpr ?_⟩
    intro P h t
    refine (P.free_bound _).trans (exp_le_exp.mpr ?_)
    change |u P*t^2| * ‖P.D‖ ≤ (|C| * |M|+1) * (1+t^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),mul_right_comm]
    have hl := (hu P h).trans (le_abs_self _)
    have hr := h.1.trans (le_abs_self _)
    exact mul_le_mul ((mul_le_mul hl hr (norm_nonneg _) (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)) (le_add_of_nonneg_left zero_le_one)
        (sq_nonneg _) (by positivity)
  have hw := (q_const (f := u) (M := C) (S := box n k M)
    (fun i hi => by rw [Real.norm_eq_abs];exact hu i hi)).mul ((q_time _).pow 2)
  refine ExpScale.grows.one ?_ hv ?_
  · exact Eventually.of_forall fun z =>
      (z.1.free_smooth.of_le (show 1 ≤ (⊤ : WithTop ℕ∞) from le_top)).contDiffAt.comp _
        (contDiffAt_const.mul (contDiffAt_id.pow _))
  apply ((hw.derivative le_rfl).smul ((qD n k M).value.mul hv)).congr
  filter_upwards [hw.1] with z hz
  exact ((z.1.free_deriv _).scomp (z.2)
    (hz.differentiableAt (by norm_num)).hasDerivAt).deriv.symm

def core (P : Passage n k) (t : ℝ) :=
  Tail.polynomial P.ξ t • (P.free (-(P.σ^2/2)*t^2) * cx P.B * P.free ((P.σ^2/2)*t^2))

theorem central_eq (P : Passage n k) : P.central = Tail.weighted P.core := by
  funext t
  unfold central Tail.weighted core profile Tail.polynomial
  rw [smul_smul,show -(P.σ^2/2)*t^2 = -(P.σ^2*t^2/2) by ring,
    show P.σ^2/2*t^2 = P.σ^2*t^2/2 by ring]

theorem q_core (n k : ℕ) (M : ℝ) :
    (quadratic (box n k M)).grows 1 Prod.snd (fun z => z.1.core) := by
  have hh (P : Passage n k) (h : P ∈ box n k M) : |P.σ^2/2| ≤ M^2/2 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg P.σ) h.2.2.2 2) (by norm_num)
  have hl := q_free (u := fun P => -(P.σ^2/2)) (M := M) (n := n) (k := k)
    (C := M^2/2) (fun P h => by rw [abs_neg];exact hh P h)
  have hr := q_free (u := fun P => P.σ^2/2) hh
  have hb := q_const (S := box n k M) (f := fun P => cx P.B) (M := M)
    (fun _ h => by rw [cx_norm];exact h.2.1)
  exact (q_polynomial (S := box n k M) (ξ := Passage.ξ) (M := M) (fun _ h => h.2.2.1)).smul_one
    ((hl.mul hb).mul hr)

theorem central_bound (n k : ℕ) (M : ℝ) :
    ∃ K > (0:ℝ), ∀ P ∈ box n k M, ∀ t : ℝ,
      ‖P.central t‖ ≤ K * shape t ∧ ‖deriv P.central t‖ ≤ K * shape t := by
  simp only [central_eq]
  exact q_estimate (f := core) (q_core n k M)

theorem central_smooth (P : Passage n k) : ContDiff ℝ ⊤ P.central := by
  have h : ContDiff ℝ ⊤ (profile P.ξ) := (profile_analytic _).contDiff
  have h₁ := P.free_smooth
  unfold central
  fun_prop

theorem central_cont (P : Passage n k) : Continuous P.central := P.central_smooth.continuous

end Passage
end Crossing

