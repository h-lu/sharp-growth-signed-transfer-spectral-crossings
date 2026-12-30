module

public import Proofs.PassageClose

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

variable {E : Type} [NormedAddCommGroup E]

theorem fast.explicit {f : ι → E} (h : S.fast f) (hC : 1 ≤ C) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ z in S.along, ‖f z‖ ≤ C*exp (-c*S.size z^2) := by
  obtain ⟨b,hb,he⟩ := h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with c hc
  filter_upwards [he] with z hz
  exact hz.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hc))
    (sq_nonneg _))).trans (le_mul_of_one_le_left (exp_pos _).le hC))

theorem rapid.explicit [NormedSpace ℝ E] {f : ι → ℝ → E} (h : S.rapid 2 a f) (hC : 1 ≤ C) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ z in S.along, ContDiffAt ℝ 2 (f z) (a z) ∧
      ∀ i ≤ 2, ‖iteratedDeriv i (f z) (a z)‖ ≤ C * exp (-c*S.size z^2) := by
  have h₁ : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i ∈ Iic (2:ℕ), ∀ᶠ z in S.along,
      ‖iteratedDeriv i (f z) (a z)‖ ≤ C * exp (-c*S.size z^2) :=
    (eventually_all_finite (finite_Iic _)).mpr fun i hi => (h.2 _ hi).explicit hC
  filter_upwards [h₁] with c hc
  exact h.1.and ((eventually_all_finite (finite_Iic _)).mpr hc)

theorem relative_action (hj : j ≤ n) (hx : X.det ≠ 0) {U : Compound n j}
    (h : ‖U‖ * ‖X⁻¹‖^j ≤ r) (v : Exterior n j) :
    ‖act U v‖ ≤ r * ‖act (wedge j X) v‖ := by
  have hv : act (wedge j X⁻¹) (act (wedge j X) v) = v := by
    rw [← act_mul,← wedge_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),wedge_one,act_one]
  apply (norm_act_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (congrArg norm hv.symm).trans_le ?_
  exact (norm_act_le (wedge j X⁻¹) (act (wedge j X) v)).trans
    (mul_le_mul_of_nonneg_right (vol_le_pow _ hj) (norm_nonneg _))

theorem fast.action {Y : ι → Compound n j} {X : ι → Mat n} (hy : S.fast Y) (hd : S.diverges)
    (hj : j ≤ n) (hC : 1 ≤ C) (hx : ∀ᶠ z in S.along, (X z).det ≠ 0)
    (hi : S.moderate (fun z => (X z)⁻¹)) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ z in S.along, ∀ v : Exterior n j,
      ‖act (Y z) v‖ ≤ C*exp (-c*S.size z^2) * ‖act (wedge j (X z)) v‖ := by
  have hy' : S.fast (fun z => ‖Y z‖) := hy.mono (Eventually.of_forall fun z => (norm_norm _).le)
  have hi' : S.moderate (fun z => ‖(X z)⁻¹‖) :=
    hi.mono (Eventually.of_forall fun z => (norm_norm _).le)
  filter_upwards [(hy'.mul hd (hi'.pow j)).explicit hC] with c hc
  filter_upwards [hx,hc] with z hz h
  exact relative_action hj hz ((le_abs_self _).trans h)

theorem compound_error {X Y : ι → Path n} (h : S.close 2 a X Y) (hd : S.diverges)
    (hC : 1 ≤ C) (hx : ∀ᶠ z in S.along, (X z (a z)).det ≠ 0)
    (hi : S.moderate (fun z => (X z (a z))⁻¹)) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ z in S.along, degrees n fun j =>
      let f := fun t => wedge j (X z t) - wedge j (Y z t)
      ContDiffAt ℝ 2 f (a z) ∧ ∀ i ≤ 2,
        ‖iteratedDeriv i f (a z)‖ ≤ C*exp (-c*S.size z^2) ∧
        ∀ v : Exterior n j, ‖act (iteratedDeriv i f (a z)) v‖ ≤
          C*exp (-c*S.size z^2) * ‖act (wedge j (X z (a z))) v‖ := by
  let f (j : ℕ) (z : ι) (t : ℝ) := wedge j (X z t) - wedge j (Y z t)
  have ht (j) (hj : j ∈ Icc 1 n) :
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ z in S.along, ContDiffAt ℝ 2 (f j z) (a z) ∧
        ∀ i ≤ 2, ‖iteratedDeriv i (f j z) (a z)‖ ≤ C*exp (-c*S.size z^2) ∧
          ∀ v : Exterior n j, ‖act (iteratedDeriv i (f j z) (a z)) v‖ ≤
            C*exp (-c*S.size z^2) * ‖act (wedge j (X z (a z))) v‖ := by
    have hf : S.rapid 2 a (f j) := (h.compound hd j).2
    have he : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i ∈ Iic (2:ℕ), ∀ᶠ z in S.along,
        ∀ v : Exterior n j, ‖act (iteratedDeriv i (f j z) (a z)) v‖ ≤
          C*exp (-c*S.size z^2) * ‖act (wedge j (X z (a z))) v‖ :=
      (eventually_all_finite (finite_Iic _)).mpr fun i hi' =>
        (hf.2 _ hi').action hd hj.2 hC hx hi
    filter_upwards [hf.explicit hC,he] with c hc he'
    filter_upwards [hc,(eventually_all_finite (finite_Iic _)).mpr he'] with z hz hv
    exact ⟨hz.1,fun i hi => ⟨hz.2 _ hi,hv _ hi⟩⟩
  filter_upwards [(eventually_all_finite (finite_Icc _ _)).mpr ht] with c hc
  exact (eventually_all_finite (finite_Icc _ _)).mpr hc

end ExpScale
end Crossing

