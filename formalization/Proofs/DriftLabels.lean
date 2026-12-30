module

public import Proofs.PassageApproximation
public import Proofs.ConnectionLaw
public import Proofs.Aligned
public import Proofs.Slopes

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

theorem labels.scale_real {w : Fin n → ℂ} (hw : labels X w) (a : ℝ) :
    labels (a • X) (fun i => a • w i) := by
  by_cases ha : a = 0
  · subst a
    simpa [labels,roots,Multiset.map_const'] using labels_diagonal (fun _ : Fin n => 0)
  have ha' := Complex.ofReal_ne_zero.mpr ha
  apply labels_iff_det.mpr
  intro z
  have he : z • (1 : Mat n) - a • X = (a:ℂ) • ((z/a) • (1 : Mat n) - X) := by
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ ha',Complex.coe_smul]
  rw [he,det_smul,labels_iff_det.mp hw,← Finset.card_univ,
    ← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by rw [mul_sub,mul_div_cancel₀ _ ha',Complex.real_smul]

theorem labels.offset {w : Fin n → ℂ} (hw : labels X w) (z : ℂ) :
    labels (X - z • (1 : Mat n)) (fun i => w i - z) := by
  apply labels_iff_det.mpr
  intro c
  rw [show c • (1 : Mat n) - (X - z • 1) = (c+z) • (1 : Mat n) - X by rw [add_smul];abel,
    labels_iff_det.mp hw]
  exact Finset.prod_congr rfl fun _ _ => by ring

theorem sigma_scale (ha : 0 ≤ a) (hj : j ≤ n) (X : Mat n) :
    sigma j (a • X) = a * sigma j X := by
  obtain ⟨w,hw,ho⟩ := ordered_labels X
  have ho' : Antitone (fun i => (a • w i).re) := by
    simp only [Complex.real_smul,Complex.re_ofReal_mul]
    exact fun _ _ h => mul_le_mul_of_nonneg_left (ho h) ha
  rw [(hw.scale_real a).sigma_eq ho' hj,hw.sigma_eq ho hj,Finset.mul_sum]
  simp only [Complex.real_smul,Complex.re_ofReal_mul]

namespace Passage.bounded
variable (h : P.bounded M g)
include h

theorem groups : P.G.valid := h.1.1
theorem gap_pos : 0 < g := h.1.2.2.1
theorem boundD : ‖cx P.D‖ ≤ M := (cx_norm _).trans_le h.1.2.2.2.1
theorem boundB : ‖cx P.B‖ ≤ M := (cx_norm _).trans_le h.2.1
theorem posM : 0 ≤ M := (norm_nonneg _).trans h.boundD
theorem lowerD : radial (cx P.D) g := h.1.2.2.2.2.1
theorem diagD : P.G.diag (cx P.D) = cx P.D := h.1.2.2.2.2.2.1
theorem gap (hi : i < P.G.last) : P.γ (i+1) + g ≤ P.γ i := h.1.2.2.2.2.2.2.1 i hi
theorem pos (hi : i < P.G.count) : 0 < P.γ i := (h.1.2.2.2.2.2.2.2 i hi).1
theorem root (hi : i < P.G.count) {z : ℂ} (hz : z ∈ (block P.G (cx P.D) i).charpoly.roots) :
    z.re = P.γ i := (h.1.2.2.2.2.2.2.2 i hi).2 z hz

theorem has_root (hi : i < P.G.count) :
    ∃ z : ℂ, z ∈ (block P.G (cx P.D) i).charpoly.roots := by
  apply Multiset.card_pos_iff_exists_mem.mp
  rw [block,← charpoly_takeMat]
  exact (roots_card _).symm ▸ h.groups.size_pos hi

theorem gamma_bounds (hi : i < P.G.count) : g ≤ P.γ i ∧ P.γ i ≤ M := by
  obtain ⟨z,hz⟩ := h.has_root hi
  obtain ⟨v,hv,he,_⟩ := Spectral.block_eigen hz h.diagD
  have hr : rayleigh (cx P.D) v = P.γ i := by
    have h' : act (diagonal (fun _ : Fin n => z)) v = z • v := by
      rw [← Matrix.smul_one_eq_diagonal,Spectral.act_smul,act_one]
    rw [rayleigh,he,← h',inner_diagonal,← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,
      h.root hi hz,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))]
  rw [← hr]
  exact ⟨h.lowerD.le hv,(le_abs_self _).trans ((rayleigh_abs _ hv).trans h.boundD)⟩

theorem anti (hj : j < P.G.count) (hij : i ≤ j) : P.γ j ≤ P.γ i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hle : j < P.G.last := by unfold Groups.last;omega
    linarith [h.gap hle,h.gap_pos,ih (by omega)]

theorem separated (hj : j < P.G.count) (hij : i < j) : P.γ j + g ≤ P.γ i := by
  exact (add_le_add_left (h.anti hj hij) g).trans (h.gap (by unfold Groups.last;omega))

end Passage.bounded
end Crossing
