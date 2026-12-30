module

public import Proofs.FlowJet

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

namespace ExpScale
open Tail Whole
variable {ι : Type} {S : ExpScale ι} {a : ι → ℝ} {A : ι → Path n} {P : ι → Passage n k}

theorem close.comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ι → ℝ} {f g : ι → ℝ → E} {b : ι → ℝ → ℝ} (hd : S.diverges) (hb : S.grows 2 x b)
    (hf : S.close 2 (fun z => b z (x z)) f g) :
    S.close 2 x (fun z => f z ∘ b z) (fun z => g z ∘ b z) :=
  ⟨hb.comp hf.1,rapid.comp hd hb hf.2⟩

theorem direct_rapid [NeZero n] (hd : S.diverges) (ha : S.fast (fun z => decay (a z)))
    (h : ∀ᶠ z in S.along, smoothControl (A z) K) (hs : ∀ᶠ z in S.along, 0 ≤ a z) :
    S.close 2 a (fun z t => U (A z) 1 t 0) (fun z _ => right (A z)) := by
  have hm := (field_rapid hd ha h)
  have hv : S.moderate (fun z => U (A z) 1 (a z) 0) :=
    moderate.bounded (K := cap n K) (h.mono fun z hz => hz.1.upper _ _)
  have hf : S.grows 1 a (fun z t => U (A z) 1 t 0) := by
    refine grows.one (h.mono fun z hz => (hz.forward.of_le (by norm_num)).contDiffAt) hv ?_
    apply (hm.value.slow.mul hv).congr
    filter_upwards [h] with z hz
    exact (forward_one hz.1.2.1 _ _).deriv.symm
  refine ⟨grows.const _ _ (moderate.bounded (K := cap n K) (h.mono fun z hz => hz.1.right_le)),
    rapid.translation (h.mono fun z hz => hz.forward) ?_ ?_⟩
  · exact fast.from_decay hd ha (C := remainder n K)
      ((h.and hs).mono fun z hz => hz.1.1.direct_tail.2 _ hz.2)
  apply (hm.mul hd hf).eq
  filter_upwards [h] with z hz
  exact funext fun t => (forward_one hz.1.2.1 _ _).deriv.symm

theorem reverse_rapid [NeZero n] (hd : S.diverges) (ha : S.fast (fun z => decay (a z)))
    (h : ∀ᶠ z in S.along, smoothControl (A z) K) (hs : ∀ᶠ z in S.along, a z ≤ 0) :
    S.close 2 a (fun z t => U (A z) 1 0 t) (fun z _ => left (A z)) := by
  have hm := field_rapid hd ha h
  have hv : S.moderate (fun z => U (A z) 1 0 (a z)) :=
    moderate.bounded (K := cap n K) (h.mono fun z hz => hz.1.upper _ _)
  have hf : S.grows 1 a (fun z t => U (A z) 1 0 t) := by
    refine grows.one (h.mono fun z hz => (hz.reverse.of_le (by norm_num)).contDiffAt) hv ?_
    apply (hv.mul hm.value.slow).neg.congr
    filter_upwards [h] with z hz
    exact (reverse_one hz.1.2.1 _ _).deriv.symm
  refine ⟨grows.const _ _ (moderate.bounded (K := cap n K) (h.mono fun z hz => hz.1.left_le)),
    rapid.translation (h.mono fun z hz => hz.reverse) ?_ ?_⟩
  · exact fast.from_decay hd ha (C := remainder n K)
      ((h.and hs).mono fun z hz => hz.1.1.backward_tail.2 _ hz.2)
  apply (hf.mul_rapid hd hm).neg.eq
  filter_upwards [h] with z hz
  exact funext fun t => (reverse_one hz.1.2.1 _ _).deriv.symm

theorem free_grows (h : ∀ᶠ z in S.along, ‖(P z).D‖ ≤ M)
    (ha : ∀ᶠ z in S.along, |a z| ≤ C*S.size z) : S.grows 2 a (fun z => (P z).free) := by
  have hv : S.moderate (fun z => (P z).free (a z)) := by
    refine ⟨|C| * |M| + 1,by positivity,?_⟩
    filter_upwards [h,ha,S.one] with z hz ha' ho
    have hh := zero_le_one.trans ho
    refine ((P z).free_bound _).trans (exp_le_exp.mpr ?_)
    have hc := ha'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hh)
    rw [add_mul,mul_right_comm |C|]
    exact (mul_le_mul hc (hz.trans (le_abs_self _)) (norm_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hm : S.moderate (fun z => cx (P z).D) :=
    moderate.bounded (K := M) (h.mono fun z hz => (cx_norm _).trans_le hz)
  have h₁ := hm.mul hv
  have he (z : ι) : deriv (P z).free = fun t => cx (P z).D * (P z).free t :=
    funext fun t => ((P z).free_deriv _).deriv
  refine grows.two (Eventually.of_forall fun z =>
    ((P z).free_smooth.of_le le_top).contDiffAt) hv ?_ ?_
  · exact h₁.congr (Eventually.of_forall fun z => ((P z).free_deriv _).deriv.symm)
  apply (hm.mul h₁).congr
  filter_upwards with z
  rw [he]
  exact (((P z).free_deriv _).const_mul (cx (P z).D)).deriv.symm

end ExpScale
end Crossing

