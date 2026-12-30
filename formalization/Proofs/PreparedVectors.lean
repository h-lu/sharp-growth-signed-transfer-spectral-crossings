module

public import Proofs.TimeRoot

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

namespace Passage
variable {ω : ℝ} {W : ℕ → Vec n} {a₀ : ℕ → ℝ}

def manyWeight (P : Passage n k) (a₀ : ℕ → ℝ) (W : ℕ → Vec n) (i : ℕ) : ℝ :=
  (a₀ i)^2 * ‖P.amplitude i (W i)‖^2

theorem many_weight_pos (hf : P.fixedInput ω) (ha : a₀ P.starIndex = 1)
    (hw : P.prepared W) : P.positiveWeight (P.manyWeight a₀ W) := by
  constructor
  · rw [manyWeight,ha,hw.1,one_pow,one_mul]
    exact pow_pos (norm_pos_iff.mpr hf.2.2.2.1) _
  intro i _
  unfold manyWeight
  positivity

theorem prepared.unit (h : P.prepared W) (hf : P.fixedInput ω) (hi : i ≤ P.starIndex) :
    ‖W i‖ = 1 ∧ supported P.E (W i) := by
  rcases hi.eq_or_lt with he|hlt
  · rw [he,h.1]
    exact ⟨hf.2.1,hf.2.2.1⟩
  exact ⟨(h.2 i hlt).1,(h.2 i hlt).2.1⟩

theorem prepared.lower (h : P.prepared W) (hf : P.fixedInput ω)
    (hj : j ≤ P.starIndex) (hij : i < j) : P.amplitude i (W j) = 0 := by
  rcases hj.eq_or_lt with he|hlt
  · subst j
    rw [h.1]
    exact hf.2.2.2.2.2.1 i hij
  exact before_vanish (h.2 _ hlt).2.2.1 hij

theorem combination_support (hf : P.fixedInput ω) (hw : P.prepared W) (a₀ : ℕ → ℝ) (l : ℝ) :
    supported P.E (P.combination a₀ W l) := by
  intro t ht
  unfold combination
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact ((hw.unit hf (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.smul _) _ ht

theorem amplitude_cont (P : Passage n k) (i : ℕ) : Continuous (P.amplitude i) :=
  (toEuclideanLin (rows P.connector (P.G.part i))).continuous_of_finiteDimensional

theorem amplitude_scale (P : Passage n k) (i : ℕ) (c : ℝ) (v : Vec n) :
    P.amplitude i (c • v) = c • P.amplitude i v := act_scale _ _ _

theorem amplitude_sum (P : Passage n k) (i : ℕ) {ι : Type*} (I : Finset ι) (u : ι → Vec n) :
    P.amplitude i (∑ j ∈ I, u j) = ∑ j ∈ I, P.amplitude i (u j) :=
  map_sum (toEuclideanLin (rows P.connector (P.G.part i))) u I

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem combination_limit (ha : a₀ P.starIndex = 1) (hw : P.prepared W) :
    Tendsto (P.combination a₀ W) atTop (𝓝 P.w) := by
  have ht (i : ℕ) (hi : i ∈ Finset.range P.starIndex) :
      Tendsto (fun l : ℝ => (a₀ i * exp (-l*P.action i (P.endpoint P.starIndex))) • W i)
        atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero,zero_smul] using
      ((tendsto_decay tendsto_id (hp.action_pos (Finset.mem_range.mp hi))).const_mul (a₀ i)).smul
        (tendsto_const_nhds (x := W i))
  have he := (tendsto_finsetSum _ ht).add (tendsto_const_nhds (x := P.w))
  unfold combination
  simp only [Finset.sum_range_succ,ha,hw.1,hp.endpoint_action hp.star_lt,mul_zero,exp_zero,
    one_mul,one_smul]
  simpa only [Finset.sum_const_zero,zero_add] using he

theorem prepared_entry (hr : P.rotating ω) (hf : P.fixedInput ω)
    (ha : a₀ P.starIndex = 1) (hw : P.prepared W) :
    ∀ᶠ l in atTop, ‖P.preparedInput ω a₀ W l‖ = 1 ∧ supported P.E (P.preparedInput ω a₀ W l) := by
  have hn := (hp.combination_limit ha hw).norm
  rw [hf.2.1] at hn
  filter_upwards [hn.eventually (lt_mem_nhds one_pos)] with l hl
  let v := unit (P.combination a₀ W l)
  have hv : supported P.E v := (combination_support hf hw a₀ l).smul _
  have he : P.preparedInput ω a₀ W l = act (P.rotation (l/2)) v := by
    rw [preparedInput,turn_exp (hp.first_pair hr.1),hp.rotate_E hr hv,div_mul_eq_mul_div]
  rw [he,hp.rotation_norm hr.2.1]
  exact ⟨unit_norm (norm_pos_iff.mp hl),supported.act (hp.diagRot _) hv⟩

theorem prepared_turn (hr : P.rotating ω) (a₀ : ℕ → ℝ) (W : ℕ → Vec n) (l : ℝ) :
    P.turn (P.preparedInput ω a₀ W l) (-l*ω/2) = unit (P.combination a₀ W l) := by
  rw [preparedInput,turn_exp (hp.first_pair hr.1),turn_add (hp.first_pair hr.1),
    show -l*ω/2+l*ω/2 = 0 by ring,turn_zero]

end bounded
end Passage
end Crossing
