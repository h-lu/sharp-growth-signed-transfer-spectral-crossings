module

public import Proofs.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

theorem det_inv {X : Mat n} (hd : X.det ≠ 0) : X⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero hd

theorem det_prod {X Y : Mat n} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    (X*Y).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero hx hy

theorem invSmall [NeZero n] {X : Mat n} (h : ‖X‖ ≤ 1/2) :
    (1+X).det ≠ 0 ∧ ‖(1+X)⁻¹‖ ≤ 2 ∧ ‖(1+X)⁻¹ - 1‖ ≤ 2*‖X‖ := by
  have hu := Adapt.stable_inverse (X := 1+X) (B := 1) (K := 1)
    (by simp) (by simp) (by simpa using h)
  have hv : ‖(1+X)⁻¹‖ ≤ 2 := by simpa using hu.2
  have he : (1+X)⁻¹ - 1 = -(1+X)⁻¹ * X := by
    have hi := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu.1)
    rw [mul_add,mul_one] at hi
    rw [neg_mul]
    conv_lhs => rhs;rw [← hi]
    abel
  refine ⟨hu.1,hv,?_⟩
  rw [he,neg_mul,norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

theorem Terminal.change_eq (he : 0 < T.ε) (x : ℝ) :
    T.rhsK x * T.V x + (1 + T.K x) * T.ε⁻¹ • T.rhsV x =
      T.ε⁻¹ • (moving T.A T.P T.c T.b T.ε x * ((1+T.K x)*T.V x)) := by
  have hd : T.rhsV x =
      (T.Λ x - T.ε • T.G.diag (T.D x * (1+T.K x))) * T.V x := by
    rw [rhsV,mul_add,mul_one,Groups.diag_add,smul_add,sub_add_eq_sub_sub]
  rw [hd,rhsK]
  change _ = T.ε⁻¹ • ((T.Λ x - T.ε • T.D x) * ((1+T.K x)*T.V x))
  simp only [Groups.off,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
    smul_sub,inv_smul_smul₀ he.ne',add_mul,mul_add,mul_one,one_mul,mul_assoc,smul_add]
  abel

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem evolve (he : 0 < T.ε) :
    Evolves (moving T.A T.P T.c T.b T.ε) T.ε T.c T.b (fun y => (1+T.K y)*T.V y) := by
  apply evolves_classical ((contDiffOn_const.add h.eqs.1).mul h.eqs.2.1) h.sep.cb.le
  intro y hy
  rw [← change_eq he]
  have hu := (h.eqs.2.2.2.2.2 y hy).2.2.2
  exact (hu.1.const_add 1).mul hu.2

theorem invertUx (hx : x ∈ Icc T.a T.b) : (T.Ux x).det ≠ 0 := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le h.sep.ab).mpr h.sep.int
  exact Matrix.det_ne_zero_of_right_inverse (U_mul_reverse h.sep.ab hi left_mem_uIcc (iw hx) _)

theorem invertB (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) : (T.B x).det ≠ 0 := by
  let _ : NeZero n := ⟨h.sep.groups.dim_pos.ne'⟩
  exact det_prod (h.frame.det hx) (invSmall ((h.Kbound hx).trans hs)).1

theorem invertX (hs : H₀*T.ε ≤ 1/2) : T.X.det ≠ 0 :=
  det_prod (det_inv (h.invertB hs (left_mem_Icc.mpr h.sep.cb.le)))
    (h.invertUx ⟨h.sep.ac,h.sep.cb.le⟩)

theorem factor (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) :
    T.Ux x = T.B x * T.V x * T.X := by
  have hab := h.sep.ab
  have hcb := h.sep.cb.le
  have hp : AbsolutelyContinuousOnInterval T.P T.c T.b :=
    ContDiffOn.absolutelyContinuousOnInterval (by rw [uIcc_of_le hcb];exact h.frame.1)
  have ho := moving_solves hcb he hp (fun _ hx => h.frame.det hx) (h.evolve he) T.X
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h.sep.int
  have hc := left_mem_Icc.mpr hcb
  have hh := ho.eval h.sep.smooth.continuousOn hc hx
  have hU : U T.A T.ε x T.c * T.Ux T.c = T.Ux x :=
    U_compose hab hi left_mem_uIcc (iw ⟨h.sep.ac,hcb⟩) (iw ⟨h.sep.ac.trans hx.1,hx.2⟩) _
  rw [h.eqs.2.2.1,mul_one,← mul_assoc (T.P x)] at hh
  have hv : T.P T.c * (1+T.K T.c) * T.X = T.Ux T.c :=
    Matrix.mul_nonsing_inv_cancel_left (T.B T.c) _ (isUnit_iff_ne_zero.mpr (h.invertB hs hc))
  rw [hv,hU] at hh
  exact hh.symm


theorem end_lower : T.G.lowerUnit (1+T.K T.b) := by
  intro i j hij
  rw [Matrix.add_apply]
  rcases hij.eq_or_lt with he|he
  · have hh := congrArg (fun X : Mat n => X i j)
      (h.Kdiag (right_mem_Icc.mpr h.sep.cb.le))
    simp [Groups.diag,he] at hh
    rw [hh,add_zero]
  rw [h.eqs.2.2.2.2.1 i j he,add_zero]

theorem row (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) : T.rowIdentity := by
  have hb := right_mem_Icc.mpr h.sep.cb.le
  have hg := h.sep.groups
  have hX := h.invertX hs
  have hV := h.Vdet hb
  have hz : (T.P T.b)⁻¹ * T.Ux T.b = (1+T.K T.b)*(T.V T.b*T.X) := by
    rw [h.factor he hs hb,B,← mul_assoc,← mul_assoc,← mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.frame.det hb)),one_mul,mul_assoc]
  have hr : T.R = T.V T.b * residualRows T.G T.X := by
    rw [R,Rof,hz,(projectRows _ hg _ (det_prod hV hX)).2.2.1 _ h.end_lower,
      (projectRows _ hg _ hX).2.2.2 _ (h.Vdiag hb) hV]
  refine ⟨hr,?_⟩
  intro x hx
  rw [h.factor he hs hx,H,hr]
  simp only [mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hV),
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (h.Vdet hx)),
    ← (lowerFactor_spec hg hX).2]

theorem factorization (he : positiveTime T.ε) (hs : H₀*T.ε ≤ 1/2)
    (hd : BlockFlows.decay T.G (T.Λ+T.errorPath) T.c T.b T.ε C μ) :
    T.factorization C μ := by
  refine ⟨fun x hx => ⟨h.invertB hs hx,h.Vdet hx,h.factor he.1 hs hx⟩,?_⟩
  intro t ht x hx i hi j hj
  have hx' : x ∈ Icc T.c T.b := ⟨ht.1.trans hx.1,hx.2⟩
  have h' := hd t ht x hx i hi j hj
  rw [BlockFlows.ratioNorm,← h.Vratio ht hx',← h.Vratio hx' ht,Groups.block_mul (h.Vdiag hx'),
    Groups.block_mul (h.Vdiag ht),← Groups.block_inv (h.Vdiag ht) (h.Vdet ht),
    ← Groups.block_inv (h.Vdiag hx') (h.Vdet hx')] at h'
  exact h'

end Terminal.data

theorem factorization_near (n : ℕ) (M L g F H₀ : ℝ) (hg : 0 < g) :
    ∃ C > (0:ℝ), nearZero fun ε => positiveTime ε ∧ H₀*ε ≤ 1/2 ∧
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        T.factorization C (g/2) ∧ T.rowIdentity := by
  obtain ⟨C,hC,h⟩ := BlockFlows.constants n M F (errCost_pos n F H₀) hg
  have hh : Tendsto (fun ε => H₀*ε) (𝓝[>] 0) (𝓝 0) := by simpa using eps_tends.const_mul H₀
  refine ⟨C,hC,?_⟩
  unfold nearZero at *
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,
    hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),h] with ε he he' hk h
  refine ⟨⟨he,he'⟩,hk.le,?_⟩
  intro T heq hd
  subst ε
  have hp : positiveTime T.ε := ⟨he,he'⟩
  refine ⟨hd.factorization hp hk.le (h _ _ _ _ _ _ _ _ hd.sep hd.frame hd.errorCont
    (fun _ hx => hd.errorBound hp hx) ?_),hd.row he hk.le⟩
  intro y _
  rw [Terminal.errorPath,Groups.diag_smul,Groups.diag_diag]

end Crossing
