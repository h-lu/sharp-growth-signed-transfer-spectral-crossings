module

public import Proofs.RotationSum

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
variable {ι : Type*} {f : Filter ι} {L X₀ T : ι → ℝ} {V : ι → Vec n} {z η : ℝ}

theorem shifted_tendsto (hL : Tendsto L f atTop) (hT : Tendsto T f (𝓝 t)) (z : ℝ) :
    Tendsto (fun u => z+T u/L u) f (𝓝 z) := by
  simpa only [add_zero] using (hT.div_atTop hL).const_add z

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem exit_estimates (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hz : 0 < z) :
    ∃ x₀ ∈ Ioo 0 z, ∃ K > (0:ℝ), ∀ᶠ l in atTop, ∀ v : Vec n, ‖v‖ = 1 →
      supported P.E v → P.levelControl l b x₀ K v := by
  obtain ⟨r,hr,hw⟩ := exit_data n k hb hp.2.2.2 hd one_pos hp.gap_pos M
  obtain ⟨x₀,hx,hxz⟩ := exists_between (lt_min hr.1 hz)
  obtain ⟨K,H,C,μ,hK,_,_,_,he⟩ := hw x₀ ⟨hx,(lt_min_iff.mp hxz).1⟩
  refine ⟨x₀,⟨hx,(lt_min_iff.mp hxz).2⟩,K,hK,?_⟩
  filter_upwards [he] with l hl v hv hs
  exact (hl P hp rfl hm).levels v hv (hs.norm_restrict.trans hv).ge

theorem exact_norm_limit (hb : 1 < b) (hz : z ∈ Ioo 0 b) (hy : 0 ≤ y)
    (hL : Tendsto L f atTop) (hX : Tendsto X₀ f (𝓝 z)) (hv : ∀ᶠ u in f, ‖V u‖ = 1)
    (h : Tendsto (fun u => ‖act (P.model (L u) (X₀ u)) (V u)‖^2) f (𝓝 (y^2))) :
    Tendsto (fun u => ‖act (P.exact (L u) (X₀ u)) (V u)‖) f (𝓝 y) := by
  obtain ⟨x₀,hx,hxz⟩ := exists_between hz.1
  obtain ⟨C,c,_,hc,_,ha⟩ := passageApproximation n k M g b x₀ P.σ hb hx hp.2.2.2
  have hh : Tendsto (fun u => ‖act (P.model (L u) (X₀ u)) (V u)‖) f (𝓝 y) := by
    simpa only [sqrt_sq hy,sqrt_sq (norm_nonneg _)] using h.sqrt
  apply hh.congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((gaussian_zero hc C).comp hL) (.of_forall fun _ => dist_nonneg)
  filter_upwards [hL.eventually ha,hX.eventually_mem (Icc_mem_nhds hxz hz.2),hv]
    with u hu hx' hv'
  rw [dist_comm,Real.dist_eq]
  exact (abs_norm_sub_norm_le _ _).trans ((hu _ hp rfl _ hx').abs_vector hv')

theorem time_accuracy (hb : 1 < b) (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hz : z ∈ Ioo 0 b) (hL : Tendsto L f atTop) (hT : Tendsto T f (𝓝 t))
    (hv : ∀ᶠ u in f, ‖V u‖ = 1 ∧ supported P.E (V u))
    (h : Tendsto (fun u => ‖act (P.model (L u) (z+T u/L u)) (V u)‖^2) f (𝓝 1))
    (hη : 0 < η) :
    ∀ᶠ u in f, ∃ xe, P.hitAt (L u) b (V u) xe ∧
      |L u*(1+xe)-L u*(1+z)-T u| ≤ η := by
  obtain ⟨x₀,hx,K,hK,he⟩ := hp.exit_estimates hb hd hm hz.1
  have hX := shifted_tendsto hL hT z
  have hn := hp.exact_norm_limit hb hz zero_le_one hL hX (hv.mono fun _ hu => hu.1)
    (by simpa only [one_pow] using h)
  have hh := (hn.log one_ne_zero).abs
  rw [log_one,abs_zero] at hh
  filter_upwards [hL.eventually he,hL.eventually (eventually_gt_atTop 0),
    hX.eventually_mem (Icc_mem_nhds hx.2 hz.2),hv,hh.eventually_le_const (mul_pos hη hK)]
    with u he' hl hx' hv' ht
  have hc := he' _ hv'.1 hv'.2
  obtain ⟨xe,hxe⟩ := hc.hit
  have hlev : |P.trueLevel (L u) (V u) (z+T u/L u)| ≤ 1/(L u)*(η*K) := by
    rw [trueLevel,level,abs_mul,abs_of_pos (one_div_pos.mpr hl)]
    exact mul_le_mul_of_nonneg_left ht (one_div_pos.mpr hl).le
  have heq : L u*(1+xe)-L u*(1+z)-T u = L u*(xe-(z+T u/L u)) := by field_simp;ring
  refine ⟨xe,hxe,?_⟩
  rw [heq,abs_mul,abs_of_pos hl]
  exact (mul_le_mul_of_nonneg_left (hc.compare hK hx' hlev hxe) hl.le).trans_eq
    (by field_simp)

end bounded
end Passage
end Crossing
