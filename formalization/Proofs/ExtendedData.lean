module

public import Proofs.AttachInput

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows
variable {M₁ : ℝ}

theorem spectralFrame.change {Y : Path n} (h : spectralFrame G A P c b F)
    (he : EqOn Y A (Icc c b)) : spectralFrame G Y P c b F := by
  refine ⟨h.1,?_⟩
  intro t ht
  simp only [conjugated,he ht]
  exact h.2 t ht

theorem simplePairs.change {Y : Path n} (h : simplePairs G A c b M₂ δ)
    (he : EqOn Y A (Icc c b)) : simplePairs G Y c b M₂ δ := by
  refine ⟨h.1,h.2.1.congr (fun _ ht => he ht),?_⟩
  intro t ht
  rw [he ht,iteratedDerivWithin_congr he ht]
  exact h.2.2 t ht

theorem eigenFrame.change {Y : Path n} (h : eigenFrame G A P c b F)
    (he : EqOn Y A (Icc c b)) : eigenFrame G Y P c b F := by
  refine ⟨h.1.change he,h.2.1,?_⟩
  intro t ht
  simp only [conjugated,he ht]
  exact h.2.2 t ht

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem expanded_sep (hz : ‖T.multiplier Z - 1‖ ≤ 1/2) :
    separated T.G (T.expanded Z).A (T.a-1) T.c T.b M (L+1) g := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  have he := h.expanded_eq Z
  have hl := h.sep.2.2.2.2.1
  refine ⟨h.sep.groups,h.sep.two,by linarith [h.sep.ac],h.sep.cb,by linarith,h.sep.posG,
    Attach.total hz h.sep.ab h.sep.int _,h.sep.smooth.congr (fun _ ht => he ht),?_⟩
  intro t ht
  rw [he ht,diffAt,derivWithin_congr he (he ht)]
  refine ⟨h.sep.bound ht,?_⟩
  intro i hi
  dsimp only [gap]
  rw [he ht]
  exact h.sep.gap_le ht hi

theorem expanded_Λ (Z : Mat n) (hx : x ∈ Icc T.c T.b) :
    (T.expanded Z).Λ x = T.Λ x := by
  rw [Λ,conjugated,h.expanded_eq Z hx]
  rfl

theorem expanded_data (hz : ‖T.multiplier Z - 1‖ ≤ 1/2) :
    (T.expanded Z).data M (L+1) g F H₀ := by
  obtain ⟨hc,hv,hi,hb,ha,hu⟩ := h.eqs
  refine ⟨h.expanded_sep hz,h.frame.change (h.expanded_eq Z),hc,hv,hi,hb,ha,?_⟩
  intro t ht
  have hk : (T.expanded Z).rhsK t = T.rhsK t := by
    simp only [rhsK,h.expanded_Λ Z ht]
    rfl
  have hw : (T.expanded Z).rhsV t = T.rhsV t := by
    rw [rhsV,h.expanded_Λ Z ht]
    rfl
  rw [hk,hw]
  exact hu t ht

theorem expanded_Q (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ 1/2)
    (x : ℝ) (W : ℕ → ℝ) (o : Gauge) :
    (T.expanded Z).Q o W x = T.Qof o W Z x := by
  have hS (i : ℕ) : S (T.expanded Z).A i T.b T.c = S T.A i T.b T.c := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le h.sep.cb.le] at hy
    simp only [h.expanded_eq Z hy]
  have hl (i : ℕ) : (T.expanded Z).lossAt o W Z i = T.lossAt o W Z i := by
    change S (T.expanded Z).A (T.G.q i) T.b T.c + _ = _
    rw [hS];rfl
  have hb : (T.expanded Z).Ux (T.expanded Z).b = Z := h.expanded_b he hz
  simp only [Q,Qof,hb,hl]
  rfl

theorem expanded_Y (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ 1/2) :
    (T.expanded Z).Y = T.Yof Z := by
  have hb : (T.expanded Z).Ux (T.expanded Z).b = Z := h.expanded_b he hz
  funext x
  rw [Y,hb]
  rfl

theorem expanded_phase (he : 0 < T.ε) (hz : ‖T.multiplier Z - 1‖ ≤ 1/2)
    (hx : x ∈ Icc T.c T.b) :
    (T.expanded Z).phaseY x = T.phaseYof Z x := by
  have hf : (T.expanded Z).phase x = T.phase x := by
    unfold phase
    congr 1
    funext l
    congr 2
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Icc T.c T.b := uIcc_subset_Icc hx (right_mem_Icc.mpr h.sep.cb.le) hy
    simp only [h.expanded_Λ Z hy']
    rfl
  have hb : (T.expanded Z).Ux (T.expanded Z).b = Z := h.expanded_b he hz
  rw [phaseY,hb,phaseYof,hf]
  rfl

end Terminal.data
end Crossing

