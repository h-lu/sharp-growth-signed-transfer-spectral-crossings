module

public import Proofs.JetScale
public import Proofs.FreeFlight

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

namespace Tail
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ι}

def quadratic (S : Set ι) : ExpScale (ι × ℝ) where
  along := 𝓟 (S ×ˢ univ)
  size := fun z => 1+z.2^2
  one := Eventually.of_forall fun _ => le_add_of_nonneg_right (sq_nonneg _)

theorem along {Q : ι × ℝ → Prop} :
    (∀ᶠ z in (quadratic S).along, Q z) ↔ ∀ i ∈ S, ∀ t : ℝ, Q (i,t) := by
  rw [quadratic,Filter.eventually_principal]
  exact ⟨fun h i hi t => h _ ⟨hi,mem_univ t⟩,fun h z hz => h _ hz.1 z.2⟩

theorem q_time (S : Set ι) :
    (quadratic S).grows 1 Prod.snd (fun _ t => t) := by
  apply ExpScale.grows.one
  · exact Eventually.of_forall fun _ => contDiffAt_id
  · apply ExpScale.moderate.of_le (K := 1)
    rw [along]
    intro i hi t
    change ‖t‖ ≤ 1*(1+t^2)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]
  simpa using (quadratic S).constant (1:ℝ)

theorem q_const {f : ι → E} (h : ∀ i ∈ S, ‖f i‖ ≤ M) :
    (quadratic S).grows 1 Prod.snd (fun z _ => f z.1) :=
  ExpScale.grows.const _ _ (ExpScale.moderate.bounded (K := M) (along.mpr fun i hi _ => h i hi))

theorem quartic (C t : ℝ) :
    exp (-(t^4)) * exp (C * (1+t^2)) ≤ exp (C+(C+1)^2) * shape t := by
  rw [shape,decay,gauss,← exp_add,← exp_add,← exp_add,exp_le_exp]
  nlinarith [sq_nonneg (C+1-t^2/2),sq_nonneg (t^2)]

def weighted (f : ℝ → E) (t : ℝ) := exp (-(t^4)) • f t

theorem q_bound {f : ι × ℝ → E} (hf : (quadratic S).moderate f) :
    ∃ K > (0:ℝ), ∀ i ∈ S, ∀ t, ‖exp (-(t^4)) • f (i,t)‖ ≤ K * shape t := by
  obtain ⟨C,_,hc⟩ := hf
  refine ⟨_,exp_pos (C+(C+1)^2),?_⟩
  intro i hi t
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (along.mp hc i hi t) (exp_pos _).le).trans (quartic C t)

theorem weighted_deriv {f : ℝ → E} (hf : DifferentiableAt ℝ f t) :
    deriv (weighted f) t = exp (-(t^4)) • (deriv f t + (-4*t^3) • f t) := by
  have h : HasDerivAt (fun t : ℝ => -(t^4)) (-4*t^3) t := by
    convert ((hasDerivAt_id' t).pow 4).neg using 1
    norm_num
  unfold weighted
  rw [deriv_fun_smul h.exp.differentiableAt hf,h.exp.deriv,smul_add,smul_smul]

theorem q_estimate {f : ι → ℝ → E}
    (hf : (quadratic S).grows 1 Prod.snd (fun z => f z.1)) :
    ∃ K > (0:ℝ), ∀ i ∈ S, ∀ t : ℝ,
      ‖weighted (f i) t‖ ≤ K * shape t ∧ ‖deriv (weighted (f i)) t‖ ≤ K * shape t := by
  obtain ⟨K,hK,h₀⟩ := q_bound hf.value
  have h₁ := (hf.derivative le_rfl).add
    ((((quadratic S).constant (-4:ℝ)).mul ((q_time S).value.pow 3)).smul hf.value)
  obtain ⟨D,_,h₂⟩ := q_bound h₁
  refine ⟨max K D,hK.trans_le (le_max_left ..),?_⟩
  intro i hi t
  rw [weighted_deriv ((along.mp hf.1 i hi t).differentiableAt (by norm_num))]
  exact ⟨(h₀ i hi t).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (shape_pos _).le),
    (h₂ i hi t).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (shape_pos _).le)⟩

def polynomial (ξ : Fin k → ℝ) (t : ℝ) := ∏ i, (t-ξ i)^2

theorem q_polynomial {ξ : ι → Fin k → ℝ} (h : ∀ i ∈ S, ∀ j, |ξ i j| ≤ M) :
    (quadratic S).grows 1 Prod.snd (fun z => polynomial (ξ z.1)) := by
  unfold polynomial
  apply ExpScale.grows.prod (S := quadratic S) (u := fun j (z : ι × ℝ) t => (t-ξ z.1 j)^2) Finset.univ
  intro j _
  exact ((q_time S).sub (q_const (f := fun i => ξ i j) (M := M)
    (fun i hi => by rw [Real.norm_eq_abs];exact h i hi j))).pow _

end Tail
end Crossing

