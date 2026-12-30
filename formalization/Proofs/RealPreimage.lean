module

public import Proofs.Reached
public import Proofs.Real
public import Proofs.Twist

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

theorem realVec.cx (v : RVec n) : realVec (cxVec v) := fun _ => rfl

theorem realVec.add (hv : realVec v) (hu : realVec u) : realVec (v+u) :=
  fun i => by simp [hv i,hu i]

theorem realVec.smul (hv : realVec v) (r : ℝ) : realVec (r • v) :=
  fun i => by simp [hv i]

theorem realVec.unit (hv : realVec v) : realVec (unit v) := hv.smul _

theorem realMat.action (hz : realMat Z) (hv : realVec v) : realVec (act Z v) := by
  intro i
  change (∑ j, Z i j * v j).im = 0
  unfold realVec at hv
  simp [hz i,hv]

theorem realMat.inv (hz : realMat Z) (hd : Z.det ≠ 0) : realMat Z⁻¹ := by
  rw [← conjugate_fixed]
  symm
  apply Matrix.inv_eq_right_inv
  have he := (conjugate_fixed Z).mpr hz
  calc
    _ = conjugate n (Z*Z⁻¹) := by rw [conjugate_mul,he]
    _ = _ := by rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),(conjugate_fixed _).mpr (real_one _)]

theorem realMat.act_re (hz : realMat Z) (v : Vec n) :
    act Z (cxVec (realPart v)) = cxVec (realPart (act Z v)) := by
  rw [← cx_matRe hz,cxVec_act,cx_real_act]

theorem realMat.act_im (hz : realMat Z) (v : Vec n) :
    act Z (cxVec (imagPart v)) = cxVec (imagPart (act Z v)) := by
  rw [← cx_matRe hz,cxVec_act,cx_imag_act]

theorem supported.re (h : supported I v) : supported I (cxVec (realPart v)) :=
  fun i hi => by simp [cxVec,realPart,h i hi]

theorem supported.im (h : supported I v) : supported I (cxVec (imagPart v)) :=
  fun i hi => by simp [cxVec,imagPart,h i hi]

theorem kernel_vector (Z : Mat n) (h : I.card < J.card) :
    ∃ v : Vec n, v ≠ 0 ∧ supported J v ∧ v ∈ kerRows Z I := by
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.toEuclideanLin (rect Z I J))
      (by simpa using h))
  have hs := insert_supported u
  refine ⟨insertVec J u,norm_ne_zero_iff.mp (by rw [norm_insert];exact norm_ne_zero_iff.mpr hu'),hs,?_⟩
  change act (rows Z I) _ = 0
  rw [← act_rect Z _ hs,restrict_insert]
  exact hu

theorem real_kernel_vector (Z : Mat n) (h : I.card < J.card) :
    ∃ v : Vec n, ‖v‖ = 1 ∧ supported J v ∧ v ∈ kerRows Z I ∧ (realMat Z → realVec v) := by
  obtain ⟨v,hv,hs,hk⟩ := kernel_vector Z h
  suffices ∃ u : Vec n, u ≠ 0 ∧ supported J u ∧ u ∈ kerRows Z I ∧ (realMat Z → realVec u) by
    obtain ⟨u,hu,hh,ha,hr⟩ := this
    refine ⟨unit u,unit_norm hu,hh.smul _,?_,fun hz => (hr hz).unit⟩
    change act (rows Z I) u = 0 at ha
    show act (rows Z I) (unit u) = 0
    rw [unit,act_scale,ha,smul_zero]
  by_cases hz : realMat Z
  · by_cases hu : cxVec (realPart v) = 0
    · have hi : cxVec (imagPart v) ≠ 0 := by
        intro hi
        have h' := vec_parts_sq v
        rw [← cxVec_norm,← cxVec_norm (imagPart v),hu,hi,norm_zero] at h'
        nlinarith [norm_pos_iff.mpr hv]
      refine ⟨_,hi,hs.im,kerRows.mem.mpr ?_,fun _ => realVec.cx _⟩
      intro i h'
      rw [hz.act_im]
      simp [cxVec,imagPart,kerRows.mem.mp hk i h']
    refine ⟨_,hu,hs.re,kerRows.mem.mpr ?_,fun _ => realVec.cx _⟩
    intro i h'
    rw [hz.act_re]
    simp [cxVec,realPart,kerRows.mem.mp hk i h']
  exact ⟨v,hv,hs,hk,fun h' => False.elim (hz h')⟩

theorem maximalRank.real_solve (h : maximalRank Z I J δ) (hd : 0 < δ) (hc : I.card ≤ J.card)
    (v : Vect I) (hv : ∀ i, (v i).im = 0) : ∃ u : Vec n, supported J u ∧
      act (rows Z I) u = v ∧ δ * ‖u‖ ≤ ‖v‖ ∧ (realMat Z → realVec u) := by
  obtain ⟨w,hw,hn⟩ := h.solve hd hc v
  let z := insertVec J (act (rect Z I J)ᴴ w)
  have hs : supported J z := insert_supported _
  have hh : act (rows Z I) z = v := by rw [← act_rect Z _ hs];simpa only [z,restrict_insert] using hw
  have hm : δ * ‖z‖ ≤ ‖v‖ := by rwa [show ‖z‖ = _ from norm_insert _]
  by_cases hz : realMat Z
  · refine ⟨_,hs.re,?_,?_,fun _ => realVec.cx _⟩
    · rw [act_restrict,hz.act_re]
      ext i : 1
      have hi : act Z z i.val = v i := congrArg (fun x : Vect I => x i) hh
      change ((act Z z i.val).re : ℂ) = v i
      rw [hi]
      exact Complex.ext rfl (hv _).symm
    rw [cxVec_norm]
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg z)).mp
      (by rw [vec_parts_sq z];exact le_add_of_nonneg_right (sq_nonneg _))) hd.le).trans hm
  exact ⟨_,hs,hh,hm,fun h' => False.elim (hz h')⟩

end Crossing

