module

public import Proofs.DetCalculus
public import Proofs.Fundamental
public import Crossing.Growth

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {a b t x : ℝ} {A : Path n} {ε : ℝ}

theorem ac_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : E → F}
    (hg : ContDiff ℝ 1 g) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun u => g (f u)) a b := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn).isBounded
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) R) (isCompact_closedBall _ _)
  exact hK.comp_absolutelyContinuousOnInterval (fun _ hu => hR (mem_image_of_mem _ hu)) hf

theorem trace_int (hA : IntervalIntegrable A volume a b) :
    IntervalIntegrable (fun x => (A x).trace) volume a b := by
  let tr := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  exact intervalIntegrable_iff.mpr (tr.integrableOn_comp hA.def')

theorem deriv_det_U (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (ε : ℝ) :
    ∀ᵐ u ∂volume.restrict (Icc a b), HasDerivAt (fun v => (U A ε v t).det)
      (((A u).trace / (ε : ℂ)) * (U A ε u t).det) u := by
  filter_upwards [(evolves_U hab hA ht ε).2] with u hu
  have hd := ((det_smooth (s := 1)).differentiable one_ne_zero
    (U A ε u t)).hasFDerivAt.restrictScalars ℝ
  have h := hd.comp_hasDerivAt u hu
  rw [map_smul] at h
  change HasDerivAt _ (ε⁻¹ • fderiv ℂ Matrix.det (U A ε u t) (A u * U A ε u t)) _ at h
  rw [fderiv_det_mul,
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, ← div_eq_inv_mul] at h
  exact h

theorem det_U (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : t ∈ uIcc a b) (hx : x ∈ uIcc a b) (ε : ℝ) :
    (U A ε x t).det = Complex.exp ((∫ y in t..x, (A y).trace) / (ε : ℂ)) := by
  let g := fun v => (∫ y in t..v, (A y).trace) / (ε : ℂ)
  let f := fun v => (U A ε v t).det
  have hf : AbsolutelyContinuousOnInterval f a b :=
    ac_smooth (det_smooth.restrict_scalars ℝ) (evolves_U hab hA ht ε).1
  have hg : AbsolutelyContinuousOnInterval (fun v => Complex.exp (-g v)) a b := by
    have hleft : ContDiff ℝ 1 (fun z : ℂ => Complex.exp (-(z / (ε : ℂ)))) :=
      Complex.contDiff_exp.comp (contDiff_id.div_const _).neg
    exact ac_smooth (g := fun z : ℂ => Complex.exp (-(z / (ε : ℂ))))
      (f := fun v => ∫ y in t..v, (A y).trace) hleft (primitive_ac (trace_int hA) ht)
  have hz : ∀ᵐ u, u ∈ uIcc a b → HasDerivAt
      (fun v => Complex.exp (-g v) * f v) 0 u := by
    have hd := deriv_det_U hab hA ht ε
    rw [ae_restrict_iff' measurableSet_Icc] at hd
    filter_upwards [hd, (trace_int hA).ae_hasDerivAt_integral] with u hu hv h
    have hdg : HasDerivAt g ((A u).trace / (ε : ℂ)) u := (hv h t ht).div_const _
    have hdf : HasDerivAt f (((A u).trace / (ε : ℂ)) * f u) u :=
      hu (by rwa [uIcc_of_le hab] at h)
    convert hdg.neg.cexp.mul hdf using 1
    ring
  obtain ⟨C,hC⟩ := (hg.fun_smul hf).const_of_ae_hasDerivAt_zero hz
  have he := (hC x hx).trans (hC t ht).symm
  have h0 : g t = 0 := by simp [g]
  have h1 : f t = 1 := by simp [f, Volterra.U_self hA ht]
  simp only [smul_eq_mul, h0, neg_zero, Complex.exp_zero, h1, mul_one, Complex.exp_neg] at he
  have h := congrArg (Complex.exp (g x) * ·) he
  rw [mul_inv_cancel_left₀ (Complex.exp_ne_zero _), mul_one] at h
  exact h

namespace Support

theorem determinantFlow {n : ℕ} (a b ε : ℝ) (A : Path n)
    (hab : a ≤ b) (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) :
    intervalPairs a b fun x t =>
      (U A ε x t).det = Complex.exp ((∫ y in t..x, (A y).trace) / (ε : ℂ)) := by
  intro t ht x hx
  exact det_U hab ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA)
    (mem_uIcc_of_le ht.1 ht.2) (mem_uIcc_of_le (ht.1.trans hx.1) hx.2) ε

end Support


@[simp] theorem roots_card (B : Mat n) : (roots B).card = n := by
  rw [roots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

@[simp] theorem parts_length (B : Mat n) : (parts B).length = n := by
  rw [parts, Multiset.length_sort, Multiset.card_map, roots_card]

theorem sigma_top (B : Mat n) : sigma n B = B.trace.re := by
  rw [sigma, List.take_of_length_le (parts_length B).le, ← Multiset.sum_coe,
    parts, Multiset.sort_eq, Matrix.trace_eq_sum_roots_charpoly]
  exact (roots B).sum_hom Complex.reCLM

def topIndex (n : ℕ) : Index n n := (OrderIso.refl (Fin n)).toOrderEmbedding

theorem index_top (I : Index n n) : I = topIndex n :=
  index_eq _ _ (fun i => index_mem (topIndex n) (I i))

theorem wedge_top (B : Mat n) : wedge n B = B.det • (1 : Compound n n) := by
  ext I J
  rw [index_top I, index_top J, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rfl

theorem vol_top (B : Mat n) : vol n B = ‖B.det‖ := by
  have : Nonempty (Index n n) := ⟨topIndex n⟩
  rw [vol, wedge_top, norm_smul, norm_one, mul_one]

theorem S_top (hi : IntervalIntegrable A volume t x) :
    S A n x t = (∫ u in t..x, (A u).trace).re := by
  simp only [S, sigma_top]
  exact Complex.reCLM.intervalIntegral_comp_comm (trace_int hi)

theorem exact_top (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (he : 0 < ε) : topDegree A ε a b := by
  intro t ht x hx
  refine ⟨vol_top _, ?_⟩
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA).mono_set
    (uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2) (mem_uIcc_of_le (ht.1.trans hx.1) hx.2))
  rw [growth, vol_top, Support.determinantFlow a b ε A hab he hA t ht x hx,
    Complex.norm_exp, Real.log_exp, Complex.div_ofReal_re, S_top hi, mul_div_cancel₀ _ he.ne']

end Crossing

