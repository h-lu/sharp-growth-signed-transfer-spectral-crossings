module

public import Proofs.BlockBounds
public import Proofs.Frame
public import Proofs.SmoothBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

theorem regular_one (hc : ContinuousOn A (Icc a b)) (hb : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hm : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖A x - A y‖ ≤ M * |x-y|) :
    regular 1 M a b A := by
  simpa [regular,cs,contDiffOn_zero] using And.intro hc (And.intro hb hm)

theorem regular_diff (hc : ContDiffOn ℝ 1 A (Icc a b)) (hb : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hd : ∀ x ∈ Icc a b, ‖diffAt A a b x‖ ≤ M) : regular 1 M a b A := by
  refine regular_one hc.continuousOn hb fun x hx y hy => ?_
  rw [← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
    (hc.differentiableOn one_ne_zero) hd hy hx

theorem regular.lip (ha : regular 1 M a b A) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖A x - A y‖ ≤ M*|x-y| := by simpa using ha.modulus hx hy

theorem regular.product (ha : regular 1 M a b A) (hp : regular 1 F a b P)
    (hm : 0 ≤ M) (hf : 0 ≤ F) : regular 1 (2*M*F) a b (fun t => A t * P t) := by
  refine regular_one (ha.continuous.mul hp.continuous) (fun x hx =>
    (norm_mul_le _ _).trans ((mul_le_mul (ha.bound x hx) (hp.bound x hx) (norm_nonneg _) hm).trans
      (by nlinarith))) ?_
  intro x hx y hy
  rw [show A x * P x - A y * P y = (A x-A y) * P x + A y * (P x-P y) by noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (ha.lip hx hy) (hp.bound x hx)
      (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul (ha.bound y hy) (hp.lip hx hy)
      (norm_nonneg _) hm))).trans_eq ?_)
  ring

theorem regular.inverse (hp : regular 1 F a b P) (hd : ∀ x ∈ Icc a b, (P x).det ≠ 0)
    (hb : ∀ x ∈ Icc a b, ‖(P x)⁻¹‖ ≤ F) (hf : 0 ≤ F) :
    regular 1 (F+F^3) a b (fun t => (P t)⁻¹) := by
  refine regular_one (continuous_inverse hp.continuous hd)
    (fun x hx => (hb x hx).trans (le_add_of_nonneg_right (by positivity))) ?_
  intro x hx y hy
  have hu (t) (ht : t ∈ Icc a b) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hd t ht))
  rw [Matrix.inv_sub_inv (iff_of_true (hu x hx) (hu y hy))]
  have h := hp.lip hy hx
  rw [abs_sub_comm] at h
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (hb x hx) h (norm_nonneg _) hf))
    (hb y hy) (norm_nonneg _) (by positivity)).trans ?_)
  nlinarith [mul_nonneg hf (abs_nonneg (x-y))]

theorem regular.take (ha : regular 1 M a b A) (I : Rows n) [Nonempty I] :
    regular 1 M a b (fun x => takeMat I (A x)) := by
  refine regular_one ((takeMat I).continuous.comp_continuousOn ha.continuous)
    (fun x hx => (takeMat_le _).trans (ha.bound x hx)) ?_
  intro x hx y hy
  rw [← map_sub]
  exact (takeMat_le _).trans (ha.lip hx hy)

theorem regular.dual (ha : regular 1 M a b A) : regular 1 M a b (dual A) := by
  refine regular_one (ha.continuous.star.neg) (fun x hx => ?_) ?_
  · simpa [Crossing.dual] using ha.bound x hx
  intro x hx y hy
  unfold Crossing.dual
  rw [neg_sub_neg,← star_sub,norm_star,norm_sub_rev]
  exact ha.lip hx hy

namespace separated
variable (h : separated G A a c b M L g)
include h
theorem groups : G.valid := h.1
theorem two : 2 ≤ G.count := h.2.1
theorem ac : a ≤ c := h.2.2.1
theorem cb : c < b := h.2.2.2.1
theorem ab : a ≤ b := h.ac.trans h.cb.le
theorem length : b-a ≤ L := h.2.2.2.2.1
theorem length' : b-c ≤ L := (sub_le_sub_left h.ac b).trans h.length
theorem posL : 0 < L := (sub_pos.mpr h.cb).trans_le h.length'
theorem posG : 0 < g := h.2.2.2.2.2.1
theorem int : IntegrableOn A (Icc a b) := h.2.2.2.2.2.2.1
theorem smooth : ContDiffOn ℝ 1 A (Icc c b) := h.2.2.2.2.2.2.2.1
theorem bound (hx : x ∈ Icc c b) : ‖A x‖ + ‖diffAt A c b x‖ ≤ M :=
  (h.2.2.2.2.2.2.2.2 x hx).1
theorem gap_le (hx : x ∈ Icc c b) (hi : i < G.last) : g ≤ gap G A i x :=
  (h.2.2.2.2.2.2.2.2 x hx).2 i hi

theorem reg : regular 1 M c b A :=
  regular_diff h.smooth (fun _ hx => (le_add_of_nonneg_right (norm_nonneg _)).trans (h.bound hx))
    (fun _ hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (h.bound hx))

theorem ml : 0 ≤ M := (norm_nonneg _).trans (h.reg.bound _ (left_mem_Icc.mpr h.cb.le))

end separated


namespace spectralFrame
variable (h : spectralFrame G A P c b F)
include h
theorem det (hx : x ∈ Icc c b) : (P x).det ≠ 0 := (h.2 x hx).1
theorem norm (hx : x ∈ Icc c b) : ‖P x‖ ≤ F := (h.2 x hx).2.1
theorem invNorm (hx : x ∈ Icc c b) : ‖(P x)⁻¹‖ ≤ F := (h.2 x hx).2.2.1
theorem deriv (hx : x ∈ Icc c b) : ‖diffAt P c b x‖ ≤ F := (h.2 x hx).2.2.2.1
theorem diagonal (hx : x ∈ Icc c b) : G.diag (conjugated A P x) = conjugated A P x :=
  (h.2 x hx).2.2.2.2.1
theorem reg : regular 1 F c b P :=
  regular_diff h.1 (fun _ hx => h.norm hx) (fun _ hx => h.deriv hx)
theorem fl (hcb : c ≤ b) : 0 ≤ F := (norm_nonneg _).trans (h.norm (left_mem_Icc.mpr hcb))
theorem continuousInv : ContinuousOn (fun x => (P x)⁻¹) (Icc c b) :=
  continuous_inverse h.1.continuousOn (fun _ hx => h.det hx)
theorem continuousD (hcb : c < b) : ContinuousOn (connection P c b) (Icc c b) :=
  h.continuousInv.mul (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc hcb) le_rfl)
theorem normD (hx : x ∈ Icc c b) : ‖connection P c b x‖ ≤ F*F :=
  (norm_mul_le _ _).trans (mul_le_mul (h.invNorm hx) (h.deriv hx) (norm_nonneg _)
    ((norm_nonneg _).trans (h.norm hx)))
end spectralFrame

def baseCost (M F : ℝ) := 2*(2*(F+F^3)*M)*F
def errCost (n : ℕ) (F H₀ : ℝ) := matrixCost n * (F*F + F*F*|H₀|)

theorem baseCost_pos (M F : ℝ) : 0 ≤ baseCost |M| |F| := by unfold baseCost;positivity
theorem errCost_pos (n : ℕ) (F H₀ : ℝ) : 0 ≤ errCost n F H₀ := by
  have := matrixCost_pos n
  have h := mul_self_nonneg F
  unfold errCost;positivity

theorem frame_reg (ha : separated G A a c b M L g) (hp : spectralFrame G A P c b F) :
    regular 1 (baseCost |M| |F|) c b (conjugated A P) := by
  have hf := hp.fl ha.cb.le
  have hi := hp.reg.inverse (fun _ h => hp.det h) (fun _ h => hp.invNorm h) hf
  rw [abs_of_nonneg ha.ml,abs_of_nonneg hf]
  have := ha.ml
  exact (hi.product ha.reg (by positivity) ha.ml).product hp.reg (by positivity) hf

namespace Terminal
def errorPath (T : Terminal n) : Path n :=
  fun x => -T.ε • T.G.diag (T.D x + T.D x * T.K x)

theorem rhsV_eq (T : Terminal n) (x : ℝ) : T.rhsV x = (T.Λ x + T.errorPath x) * T.V x := by
  rw [rhsV,errorPath,Groups.diag_add,neg_smul,smul_add,← sub_eq_add_neg,sub_add_eq_sub_sub]

namespace data
variable (h : T.data M L g F H₀)
include h
theorem sep : separated T.G T.A T.a T.c T.b M L g := h.1
theorem frame : spectralFrame T.G T.A T.P T.c T.b F := h.2.1
theorem eqs : T.equations H₀ := h.2.2
theorem reg : regular 1 (baseCost |M| |F|) T.c T.b T.Λ := frame_reg h.1 h.frame
theorem Kdiag (hx : x ∈ Icc T.c T.b) : T.G.diag (T.K x) = 0 :=
  (h.eqs.2.2.2.2.2 x hx).1
theorem Kbound (hx : x ∈ Icc T.c T.b) : ‖T.K x‖ ≤ H₀*T.ε :=
  (h.eqs.2.2.2.2.2 x hx).2.1
theorem Vdiag (hx : x ∈ Icc T.c T.b) : T.G.diag (T.V x) = T.V x :=
  (h.eqs.2.2.2.2.2 x hx).2.2.1

theorem errorCont : ContinuousOn T.errorPath (Icc T.c T.b) := by
  have hd : ContinuousOn T.D (Icc T.c T.b) := h.frame.continuousD h.sep.cb
  exact ((T.G.diagCLM.continuous.comp_continuousOn
    (hd.add (hd.mul h.eqs.1.continuousOn))).const_smul (-T.ε))

theorem errorBound (he : positiveTime T.ε) (hx : x ∈ Icc T.c T.b) :
    ‖T.errorPath x‖ ≤ errCost n F H₀*T.ε := by
  have hk := (h.Kbound hx).trans (mul_le_mul (le_abs_self _) he.2.le he.1.le (abs_nonneg _))
  rw [mul_one] at hk
  have hd : ‖T.D x‖ ≤ F*F := h.frame.normD hx
  rw [errorPath,norm_smul,norm_neg,Real.norm_of_nonneg he.1.le,mul_comm,errCost]
  refine mul_le_mul_of_nonneg_right ((T.G.diag_le _).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hd
      ((norm_mul_le _ _).trans (mul_le_mul hd hk (norm_nonneg _) (mul_self_nonneg F)))))
      (matrixCost_pos _).le)) he.1.le

end data
end Terminal
end Crossing
