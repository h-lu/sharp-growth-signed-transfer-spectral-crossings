module

public import Proofs.FreeFactors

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

namespace Margins

def large (Z : Mat n) (δ : ℝ) := degrees n fun j => ∀ I J : Index n j, δ ≤ ‖wedge j Z I J‖

theorem rank (hd : 0 < δ) (hz : large Z δ) (I J : Rows n) :
    (rect Z I J).rank = min I.card J.card := by
  apply le_antisymm
  · simpa only [Fintype.card_coe] using le_min (rect Z I J).rank_le_card_height
      (rect Z I J).rank_le_card_width
  let r := min I.card J.card
  have hr : r ≤ n := (min_le_left ..).trans (by simpa using Finset.card_le_univ I)
  by_cases hp : r = 0
  · exact hp.le.trans (Nat.zero_le _)
  obtain ⟨U,hu,hu'⟩ := Finset.exists_subset_card_eq (show r ≤ I.card from min_le_left ..)
  obtain ⟨W,hw,hw'⟩ := Finset.exists_subset_card_eq (show r ≤ J.card from min_le_right ..)
  have hn := norm_pos_iff.mp (hd.trans_le (hz r ⟨Nat.pos_of_ne_zero hp,hr⟩
    (U.orderEmbOfFin hu') (W.orderEmbOfFin hw')))
  let X := (rect Z U W).submatrix (U.orderIsoOfFin hu').toEquiv (W.orderIsoOfFin hw').toEquiv
  have hh := X.rank_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  rw [show X = _ from rfl,rank_submatrix,Fintype.card_fin] at hh
  exact hh.ge.trans (Pivot.rank_mono Z hu hw)

theorem compact (n : ℕ) (B δ : ℝ) : IsCompact {Z : Mat n | ‖Z‖ ≤ B ∧ large Z δ} := by
  have hb : IsCompact {Z : Mat n | ‖Z‖ ≤ B} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : Mat n) B
  refine hb.inter_right (t := {Z : Mat n | large Z δ}) ?_
  simp only [large,degrees,Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun I =>
    isClosed_iInter fun J => isClosed_le continuous_const (continuous_minor I J).norm

section
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem no_kernel {Y : Matrix ι κ ℂ} (hr : Y.rank = Fintype.card κ) {v : Vect κ}
    (hv : v ≠ 0) : act Y v ≠ 0 := by
  have hs : (Yᴴ*Y).rank = Fintype.card κ := by rwa [Matrix.rank_conjTranspose_mul_self]
  intro he
  have h : act ((Yᴴ*Y)⁻¹ * (Yᴴ*Y)) v = 0 := by
    rw [act_mul,act_mul,he,act_zero,act_zero]
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_of_rank hs)),act_one] at h
  contradiction

theorem uniform {S : Set (Mat n)} (hc : IsCompact S) {F : Mat n → Matrix ι κ ℂ}
    (hf : Continuous F) (hr : ∀ Z ∈ S, (F Z).rank = Fintype.card κ) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ Z ∈ S, ∀ v : Vect κ, d*‖v‖ ≤ ‖act (F Z) v‖ := by
  let f := fun p : Mat n × Vect κ => ‖act (F p.1) p.2‖
  have hcf : Continuous f := Continuous.norm
    ((PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp
      ((hf.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp _ _).comp continuous_snd)))
  have h := uniform_positive_choice (hc.prod (isCompact_sphere (0 : Vect κ) 1))
    (fun _ : Unit => f) (fun _ => hcf) (by
      rintro ⟨Z,v⟩ ⟨hZ,hv⟩
      refine ⟨(),norm_pos_iff.mpr (no_kernel (hr Z hZ) ?_)⟩
      rw [Metric.mem_sphere,dist_zero_right] at hv
      exact norm_ne_zero_iff.mp (hv ▸ one_ne_zero))
  filter_upwards [h] with d hd Z hZ v
  by_cases hv : v = 0
  · simp [hv,act]
  obtain ⟨_,hh⟩ := hd (Z,unit v) ⟨hZ,by simp [unit_norm hv]⟩
  change d ≤ ‖act (F Z) (unit v)‖ at hh
  rwa [norm_act_unit,le_div_iff₀ (norm_pos_iff.mpr hv)] at hh

end
open scoped ComplexOrder in
theorem all (n : ℕ) (B : ℝ) (hd : 0 < δ) :
    ∃ d > (0:ℝ), ∀ Z : Mat n, ‖Z‖ ≤ B → large Z δ → ∀ I J, maximalRank Z I J d := by
  suffices v : ∀ᶠ d in 𝓝 (0:ℝ), ∀ I J : Rows n,
      ∀ Z ∈ {Z : Mat n | ‖Z‖ ≤ B ∧ large Z δ}, maximalRank Z I J d by
    obtain ⟨d,hd,he⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (v.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨d,hd,fun Z hZ hh I J => he I J Z ⟨hZ,hh⟩⟩
  simp only [eventually_all]
  intro I J
  have hc : Continuous (fun Z : Mat n => rect Z I J) :=
    continuous_id.matrix_submatrix Subtype.val Subtype.val
  by_cases h : I.card ≤ J.card
  · simp only [maximalRank,ite_eq_left h]
    exact uniform (compact n B δ) hc.matrix_conjTranspose (fun Z hZ => by
      rw [Matrix.rank_conjTranspose,rank hd hZ.2,min_eq_left h,Fintype.card_coe])
  simp only [maximalRank,ite_eq_right h]
  exact uniform (compact n B δ) hc (fun Z hZ => by
    rw [rank hd hZ.2,min_eq_right (le_of_not_ge h),Fintype.card_coe])

end Margins
end Crossing
