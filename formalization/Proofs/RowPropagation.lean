module

public import Proofs.TwoCuts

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

theorem Groups.lowerUnit.scaled {V : Mat n} (h : G.lowerUnit Z) (hg : G.valid)
    (hV : G.diag V = V) (hv : V.det ≠ 0) (hk : 0 ≤ K)
    (hb : ∀ i < G.count, ∀ j < i, ‖block G V i * rect Z (G.part i) (G.part j) *
      (block G V j)⁻¹‖ ≤ K) : ‖V * Z * V⁻¹ - 1‖ ≤ matrixCost n * K := by
  have hh (i j : ℕ) (W : Mat n) :
      rect (V*W*V⁻¹) (G.part i) (G.part j) =
      block G V i * rect W (G.part i) (G.part j) * (block G V j)⁻¹ := by
    rw [(G.part_stable j).right (Groups.diag_inv hV hv), (G.part_stable i).left hV,
      ← (G.part_stable j).invert hV hv |>.2]
    rfl
  apply norm_of_entries hk
  intro a b
  let s : G.part (G.group a) := ⟨a,Groups.mem_part.mpr rfl⟩
  let t : G.part (G.group b) := ⟨b,Groups.mem_part.mpr rfl⟩
  rw [Matrix.sub_apply]
  change ‖rect (V*Z*V⁻¹) _ _ s t - (1 : Mat n) a b‖ ≤ K
  rw [hh]
  rcases lt_or_ge (G.group b) (G.group a) with hm|hm
  · rw [Matrix.one_apply_ne (fun e => hm.ne (congrArg G.group e.symm)), sub_zero]
    exact (entry_le _ s t).trans (hb _ (hg.2.2.1 a) _ hm)
  have hl : rect Z (G.part (G.group a)) (G.part (G.group b)) =
      rect 1 (G.part (G.group a)) (G.part (G.group b)) := by
    ext u v
    exact h _ _ ((Groups.group_part u).le.trans (hm.trans (Groups.group_part v).ge))
  rw [hl, ← hh, Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv)]
  change ‖(1 : Mat n) a b - (1 : Mat n) a b‖ ≤ K
  simpa using hk

namespace Terminal
def transported (T : Terminal n) (x : ℝ) :=
  T.V x * lowerFactor T.G T.X * (T.V x)⁻¹

namespace data
variable (h : T.data M L g F H₀)
include h

theorem propagated (hr : T.rowIdentity) (x : ℝ) :
    T.rowImage x = T.V x * residualRows T.G T.X := by
  rw [rowImage,H,hr.1,Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _
    (isUnit_iff_ne_zero.mpr (h.Vdet (right_mem_Icc.mpr h.sep.cb.le)))]

theorem rowDet (hr : T.rowIdentity) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    (T.rowImage x).det ≠ 0 := by
  rw [h.propagated hr,Matrix.det_mul,residual_det h.sep.groups (h.invertX hs)]
  exact mul_ne_zero (h.Vdet hx) (h.invertX hs)

theorem united (hr : T.rowIdentity) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    T.unionSV x := by
  unfold unionSV sv
  rw [h.propagated hr]
  exact all_values h.sep.groups (h.invertX hs) (h.Vdiag hx)


def orderCost (n : ℕ) (K : ℝ) := overhead n ^ 2 * K

theorem ordered (he : 0 < T.ε) (hr : T.rowIdentity) (hs : H₀*T.ε ≤ 1/2)
    (hK : 0 < K) (hh : T.controlled o W K) (hx : x ∈ Icc T.c T.b)
    (hc : orderCost n K ≤ C) (hsmall : C * T.Q o W x < 1) :
    T.ordering x (1/(C * T.Q o W x)) := by
  have hp : 0 < orderCost n K := mul_pos (pow_pos (overhead_pos _) _) hK
  have hq := h.Qpos o W hx
  have hc' := mul_pos (hp.trans_le hc) hq
  refine ⟨(lt_div_iff₀ hc').mpr (by simpa),?_⟩
  intro i hi j hj l hl u hu v hv
  unfold sv at hu hv
  rw [h.propagated hr] at hu hv
  obtain ⟨hv',hh'⟩ := sv_quotient h.sep.groups (h.invertX hs) (h.Vdiag hx) (h.Vdet hx)
    hj hl hu hv
  have hu' := (large_sv h.sep.groups (h.invertX hs) (h.Vdiag hx) (h.Vdet hx)
    (hi.trans_le (Nat.sub_le _ _)) hj hu).1
  refine ⟨hv',(div_le_div_iff₀ hc' hv').mpr ?_⟩
  rw [one_mul,mul_comm u]
  apply hh'.trans
  apply mul_le_mul_of_nonneg_right _ hu'.le
  calc
    _ ≤ overhead n ^ 2 * (K * T.load o W i) * T.χ i x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh _ hi) (sq_nonneg _))
        (h.chiPos hi hx).le
    _ = orderCost n K * (T.load o W i * T.χ i x) := by unfold orderCost;ring
    _ ≤ _ := mul_le_mul hc (h.load_le he hi hx o W)
      (mul_pos (T.load_pos _ _ _) (h.chiPos hi hx)).le (hp.trans_le hc).le

def transportCost (n : ℕ) (K : ℝ) := matrixCost n * (overhead n * K)

omit h in
theorem transportCost_pos (n : ℕ) (hK : 0 < K) : 0 < transportCost n K :=
  mul_pos (matrixCost_pos _) (mul_pos (overhead_pos _) hK)

theorem transport_est (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (hK : 0 < K)
    (hh : T.controlled o W K) (hx : x ∈ Icc T.c T.b) :
    twoSided (T.transported x) (transportCost n K * T.Q o W x) := by
  have hl := (lowerFactor_spec h.sep.groups (h.invertX hs)).1
  have hp := mul_pos (overhead_pos n) hK
  have hn := (mul_pos hp (h.Qpos o W hx)).le
  have hb (i : ℕ) (hi : i < T.G.last) :
      overhead n * K * T.load o W i * T.χ i x ≤ overhead n * K * T.Q o W x := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.load_le he hi hx o W) hp.le
  unfold transported transportCost twoSided
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (h.Vdet hx)),← Matrix.mul_assoc (T.V x) (lowerFactor _ _)⁻¹,
    mul_assoc (matrixCost n)]
  constructor
  · apply hl.scaled h.sep.groups (h.Vdiag hx) (h.Vdet hx) hn
    intro i hi j hj
    exact (h.bound_cut hs hh hx hi hj).1.trans (hb _ (by unfold Groups.last;omega))
  apply (hl.inv h.sep.groups).scaled h.sep.groups (h.Vdiag hx) (h.Vdet hx) hn
  intro i hi j hj
  exact (h.bound_cut hs hh hx hi hj).2.trans (hb _ (by unfold Groups.last;omega))

end data
end Terminal
end Crossing

