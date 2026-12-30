module

public import Proofs.UniformModel
public import Proofs.Contracting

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

theorem radial.perturb (hd : radial X g) (hx : 0 ≤ x) (hp : c + ‖Z‖ ≤ x*g) :
    radial (x • X + Z) c := by
  intro v
  rw [← real_inner_coord,act_add,inner_add_right,smul_act,real_inner_smul_right]
  have hv := hd v
  rw [← real_inner_coord] at hv
  have he : |inner ℝ v (act Z v)| ≤ ‖Z‖*‖v‖^2 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (norm_act_le Z v) (norm_nonneg _)).trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_left hv hx,(abs_le.mp he).1]

theorem vanishing_inverse : Tendsto (fun l : ℝ => 1/l) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))

namespace Passage
def pulse (P : Passage n k) (ε x : ℝ) :=
  (√ε/P.σ * profile P.ξ (x/(P.σ*√ε))) • cx P.B

theorem pert_small (n k : ℕ) (M g : ℝ) (hs : 0 < σ) (hr : 0 < r) :
    ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      ∀ t, ‖P.pulse (1/l) t‖ ≤ r := by
  obtain ⟨K,hK,h⟩ := profile_bound k M
  have ht : Tendsto (fun l : ℝ => √(1/l)/σ*K*|M|) atTop (𝓝 0) := by
    simpa using ((vanishing_inverse.sqrt.div_const σ).mul_const K).mul_const |M|
  filter_upwards [ht.eventually_le_const hr] with l hl P hp hσ t
  rw [pulse,norm_smul,norm_mul,Real.norm_of_nonneg
    (div_nonneg (sqrt_nonneg _) hp.2.2.2.le)]
  rw [hσ]
  apply le_trans _ hl
  have hh (t) : ‖profile P.ξ t‖ ≤ K :=
    (h _ hp.2.2.1 t).1.trans (mul_le_of_le_one_right hK.le
      ((Tail.shape_le t).trans (Tail.gauss_le t)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hh _) (by positivity))
    (hp.boundB.trans (le_abs_self _)) (norm_nonneg _) (by positivity)

theorem bounded.radial_estimates (h : P.bounded M g) (hx : 0 < x₀)
    (he : ∀ t, ‖P.pulse ε t‖ ≤ x₀*g/2) :
    (∀ t ≤ -x₀, radial (-P.A ε t) (x₀*g/2)) ∧
    ∀ t ≥ x₀, radial (P.A ε t) (x₀*g/2) := by
  constructor
  · intro t ht
    change radial (-(t • cx P.D + P.pulse ε t)) _
    rw [neg_add,← neg_smul]
    apply h.lowerD.perturb (by linarith)
    rw [norm_neg]
    nlinarith [he t,h.gap_pos]
  intro t ht
  exact h.lowerD.perturb (Z := P.pulse ε t) (hx.le.trans ht) (by nlinarith [he t,h.gap_pos])

theorem bounded.field_cap (h : P.bounded M g) (hb : 1 < b)
    (he : ∀ t, ‖P.pulse ε t‖ ≤ 1) :
    ∀ t ∈ Icc (-1) b, ‖P.A ε t‖ ≤ b*|M| + 1 := by
  intro t ht
  apply (norm_add_le (t • cx P.D) (P.pulse ε t)).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
    (h.boundD.trans (le_abs_self _)) (norm_nonneg _) (by linarith)) (he t)

end Passage
end Crossing
