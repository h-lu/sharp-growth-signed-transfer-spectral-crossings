module

public import Proofs.FlowLimit
public import Proofs.PassageIdentity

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

theorem size_grows (S : ExpScale ι) : S.moderate S.size := by
  apply moderate.of_le (K := 1)
  filter_upwards [S.one] with i h
  rw [Real.norm_of_nonneg (zero_le_one.trans h),one_mul]

theorem grows.id (h : S.moderate a) : S.grows j a (fun _ => id) := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_id,?_⟩
  intro i _
  simp only [iteratedDeriv_id]
  split_ifs
  · exact h
  · exact S.constant _
  exact S.constant _

theorem sqrt_second (hp : 0 < x) : deriv (deriv Real.sqrt) x =
    -2 * (deriv Real.sqrt x)^3 := by
  have he : deriv Real.sqrt =ᶠ[𝓝 x] fun t => (2*√t)⁻¹ := by
    filter_upwards [lt_mem_nhds hp] with t ht
    exact (hasDerivAt_sqrt ht.ne').deriv.trans (one_div _)
  have hh := hasDerivAt_sqrt hp.ne'
  have hn : 2*√x ≠ 0 := by positivity
  rw [he.deriv_eq,he.eq_of_nhds]
  refine ((hh.const_mul 2).inv hn).deriv.trans ?_
  ring

theorem sqrt_grows (S : ExpScale ι) : S.grows 2 S.size (fun _ => Real.sqrt) := by
  have hd : S.moderate (fun z => deriv Real.sqrt (S.size z)) := by
    apply moderate.bounded (K := 1)
    filter_upwards [S.one] with z h
    have hh := one_le_sqrt.mpr h
    rw [(hasDerivAt_sqrt (zero_lt_one.trans_le h).ne').deriv,Real.norm_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (by linarith)
  refine grows.two (S.one.mono fun _ h => contDiffAt_sqrt (zero_lt_one.trans_le h).ne') ?_ hd ?_
  · apply S.size_grows.mono
    filter_upwards [S.one] with z h
    have hp := zero_le_one.trans h
    rw [Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg hp,sqrt_le_iff]
    exact ⟨hp,by nlinarith⟩
  apply ((S.constant (-2:ℝ)).mul (hd.pow 3)).congr
  exact S.one.mono fun _ h => (sqrt_second (zero_lt_one.trans_le h)).symm

theorem grows.sqrt_size {L : ι → ℝ → ℝ} (h : S.grows 2 a L)
    (hl : ∀ z, L z (a z) = S.size z) : S.grows 2 a (fun z t => √(L z t)) := by
  have hv : S.grows 2 (fun z => L z (a z)) (fun _ => Real.sqrt) := by
    rw [show (fun z => L z (a z)) = S.size from funext hl]
    exact S.sqrt_grows
  exact h.comp hv

theorem decay_fast (S : ExpScale ι) {u : ι → ℝ} (hc : 0 < c)
    (h : ∀ᶠ z in S.along, c * √(S.size z) ≤ |u z|) : S.fast (fun z => decay (u z)) := by
  refine ⟨c^4/4,by positivity,?_⟩
  filter_upwards [h,S.one] with z hz ho
  have hp := zero_le_one.trans ho
  have hm := decay_mono ((abs_of_nonneg (by positivity : 0 ≤ c * √(S.size z))).trans_le hz)
  rw [Real.norm_of_nonneg (decay_pos _).le]
  refine hm.trans_eq ?_
  rw [decay,mul_pow,show (√(S.size z))^4 = (S.size z)^2 by
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt hp]]
  congr 1
  ring

theorem close.local_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g w : ι → ℝ → E} (h : S.close j a f g)
    (he : ∀ᶠ z in S.along, w z =ᶠ[𝓝 (a z)] f z) : S.close j a w g := by
  refine ⟨h.1,?_,?_⟩
  · filter_upwards [h.2.1,he] with z hz he'
    exact hz.congr_of_eventuallyEq (he'.sub EventuallyEq.rfl)
  intro i hi
  apply (h.2.2 i hi).congr
  filter_upwards [he] with z hz
  exact (hz.symm.sub (EventuallyEq.rfl (f := g z))).iteratedDeriv_eq _

end ExpScale
end Crossing

