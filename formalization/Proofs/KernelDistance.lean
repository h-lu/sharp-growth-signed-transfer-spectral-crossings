module

public import Proofs.CutVector

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

def kerRows (Z : Mat n) (I : Rows n) := {u : Vec n | act (rows Z I) u = 0}

theorem kerRows.mem : v ∈ kerRows Z I ↔ ∀ i ∈ I, act Z v i = 0 := by
  constructor
  · intro hv i hi
    exact congrArg (fun x : Vect I => x ⟨i,hi⟩) (show act (rows Z I) v = 0 from hv)
  intro h
  change act (rows Z I) v = 0
  ext i
  exact h i.val i.property

theorem kerRows.zero (Z : Mat n) (I : Rows n) : 0 ∈ kerRows Z I := by
  show act (rows Z I) 0 = 0
  exact map_zero _

theorem kerRows.anti (Z : Mat n) (h : I ⊆ J) : kerRows Z J ⊆ kerRows Z I :=
  fun _ hv => mem.mpr (fun i hi => mem.mp hv i (h hi))

theorem kerRows.inf_lower (hz : invBound Z B) (hb : 0 < B) (v : Vec n) (I : Rows n) :
    ‖act (rows Z I) v‖ ≤ B * Metric.infDist v (kerRows Z I) := by
  rw [mul_comm,← div_le_iff₀ hb,Metric.le_infDist ⟨_,kerRows.zero _ _⟩]
  intro w hw
  change act (rows Z I) w = 0 at hw
  rw [div_le_iff₀ hb,dist_eq_norm_sub,mul_comm]
  have hs : act (rows Z I) (v-w) = act (rows Z I) v := by
    rw [act,map_sub,← act,← act,hw,sub_zero]
  rw [← hs]
  exact (act_rows_le _ _ _).trans (hz.upper _)

theorem kerRows.inf_upper (hz : invBound Z B) (v : Vec n) (I : Rows n) :
    Metric.infDist v (kerRows Z I) ≤ B * ‖act (rows Z I) v‖ := by
  let d := cutVec (act Z v) I
  have hm : v - act Z⁻¹ d ∈ kerRows Z I := by
    apply mem.mpr
    intro i hi
    rw [act,map_sub,← act,← act,← act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz.1),act_one]
    simp [d,hi]
  refine (Metric.infDist_le_dist_of_mem hm).trans ?_
  rw [dist_eq_norm_sub,sub_sub_cancel]
  refine (norm_act_le ..).trans ?_
  rw [show ‖d‖ = ‖act (rows Z I) v‖ from norm_cut _ _]
  exact mul_le_mul_of_nonneg_right hz.2.2 (norm_nonneg _)

theorem kernel_mono (G : Groups n) (Z : Mat n) (v : Vec n) :
    Monotone (kernelDistance G Z v) := by
  intro i j hij
  exact (Metric.le_infDist ⟨_,kerRows.zero _ _⟩).mpr fun _ h =>
    Metric.infDist_le_dist_of_mem (kerRows.anti Z (G.head_mono hij) h)

theorem kernel_last (hg : G.valid) (hz : Z.det ≠ 0) (hv : v ≠ 0) :
    kernelDistance G Z v G.last = 1 := by
  have h : kerRows Z Finset.univ = {0} := by
    ext u
    constructor
    · intro hu
      by_contra hne
      exact Spectral.act_nonzero hz (show u ≠ 0 from hne)
        (by ext i;exact kerRows.mem.mp hu _ (Finset.mem_univ _))
    rintro (rfl : u = 0)
    exact kerRows.zero _ _
  change Metric.infDist (unit v) (kerRows Z (G.headRows G.last)) = 1
  rw [hg.all,h,Metric.infDist_singleton,dist_zero_right,unit_norm hv]

theorem loss_decreasing (hg : G.valid) (hz : Z.det ≠ 0) (he : 0 < ε) (hv : v ≠ 0) :
    decreasingLosses G.last (lossList G Z ε v) := by
  have h : logWeight ε (kernelDistance G Z v G.last) = 0 := by
    simp [kernel_last hg hz hv,logWeight]
  constructor
  · simp [lossList,h]
  intro i hi
  have hm {j k : ℕ} (hjk : j ≤ k) := logWeight_mono he
    (show 0 ≤ kernelDistance G Z v j from Metric.infDist_nonneg) (kernel_mono G Z v hjk)
  exact ⟨EReal.neg_nonneg.mpr ((hm hi).trans_eq h),fun _ hj => EReal.neg_le_neg_iff.mpr (hm hj)⟩

end Crossing

