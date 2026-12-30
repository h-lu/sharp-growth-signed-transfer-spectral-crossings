module

public import Proofs.GramSplit
public import Proofs.GapBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

namespace Groups
def ratio (G : Groups n) (V : Mat n) (i : ℕ) : ℝ :=
  ‖rect V (G.tailRows i) (G.tailRows i)‖ * ‖(rect V (G.headRows i) (G.headRows i))⁻¹‖

def Dvol (G : Groups n) (V : Mat n) (i : ℕ) : ℝ :=
  ‖(rect V (G.headRows i) (G.headRows i)).det‖

theorem ratio_nonneg (G : Groups n) (V : Mat n) (i : ℕ) : 0 ≤ G.ratio V i := by
  unfold ratio;positivity

theorem ratio_pos (hg : G.valid) (hi : i < G.last) (hV : G.diag V = V) (hv : V.det ≠ 0) :
    0 < G.ratio V i := by
  let _ : Nonempty (G.tailRows i) := hg.tail_ne hi
  let _ : Nonempty (G.headRows i) := hg.head_ne (hi.trans hg.last_lt)
  have ht := ((G.tail_stable i).invert hV hv).1
  have hh := ((G.head_stable i).invert hV hv).1
  refine mul_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr ?_)
  · intro he; exact ht (by rw [he,Matrix.det_zero])
  intro he
  have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh)
  rw [he,mul_zero] at h
  exact zero_ne_one h

def rescale (G : Groups n) (i : ℕ) (t : ℝ) : Mat n :=
  diagonal fun k => if k ∈ G.tailRows i then (t:ℂ) else 1

theorem rescale_head (G : Groups n) (i : ℕ) (t : ℝ) (V : Mat n) :
    rect (G.rescale i t * V) (G.headRows i) (G.headRows i) =
    rect V (G.headRows i) (G.headRows i) := by
  ext k l
  have h := (mem_head.mp k.property).not_gt
  simp [rect,rescale,diagonal_mul,h]

theorem rescale_tail (G : Groups n) (i : ℕ) (t : ℝ) (V : Mat n) :
    rect (G.rescale i t * V) (G.tailRows i) (G.tailRows i) =
    (t:ℂ) • rect V (G.tailRows i) (G.tailRows i) := by
  ext k l
  simp [rect,rescale,diagonal_mul,mem_tail.mp k.property]

theorem rescale_diag (G : Groups n) (i : ℕ) (t : ℝ) :
    G.diag (G.rescale i t) = G.rescale i t :=
  diag_iff.mpr fun _ _ h => Matrix.diagonal_apply_ne _ (fun e => h (congrArg _ e))

theorem rescale_vol (hg : G.valid) (hi : i < G.last) (hV : G.diag V = V) (hv : V.det ≠ 0) :
    vol (G.q i) (G.rescale i (G.ratio V i)⁻¹ * V) = G.Dvol V i := by
  have hr := ratio_pos hg hi hV hv
  rw [vol_cut (i := i) (diag_mul (G.rescale_diag ..) hV),rescale_head]
  · rfl
  · rw [rescale_head];exact ((G.head_stable _).invert hV hv).1
  rw [rescale_head,rescale_tail,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (inv_nonneg.mpr hr.le),mul_assoc]
  exact (inv_mul_cancel₀ hr.ne').le

def hits (G : Groups n) (i : ℕ) (a : Index n q) :=
  (Finset.univ.filter (fun l => a l ∈ G.tailRows i)).card

theorem rescale_wedge (G : Groups n) (i : ℕ) (t : ℝ) (X : Mat n) (a b : Index n q) :
    wedge q (G.rescale i t * X) a b = (t:ℂ)^(G.hits i a) * wedge q X a b := by
  rw [wedge_mul,rescale,wedge_diagonal,diagonal_mul]
  simp only [← Finset.prod_filter,Finset.prod_const,hits]

theorem filter_vol {p : ℕ → Prop} [DecidablePred p] (hg : G.valid) (hi : i < G.last)
    (hV : G.diag V = V) (hv : V.det ≠ 0) (X : Mat n) (hk : 0 ≤ K)
    (hp : ∀ l, p l → G.ratio V i ^ l ≤ K) :
    ‖(Matrix.of fun a b : Index n (G.q i) =>
      if p (G.hits i a) then wedge (G.q i) (V * X) a b else 0 : Compound n (G.q i))‖ ≤
    G.Dvol V i * K * vol (G.q i) X := by
  let d := fun a : Index n (G.q i) =>
    if p (G.hits i a) then (G.ratio V i : ℂ) ^ G.hits i a else 0
  have hr := ratio_pos hg hi hV hv
  have hd : ‖diagonal d‖ ≤ K := by
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hk).mpr
    intro a
    unfold d
    split
    next h => rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le];exact hp _ h
    rwa [norm_zero]
  let Z := G.rescale i (G.ratio V i)⁻¹ * V
  have he : (Matrix.of fun a b : Index n (G.q i) =>
      if p (G.hits i a) then wedge (G.q i) (V * X) a b else 0 : Compound n (G.q i)) =
      diagonal d * wedge (G.q i) (Z * X) := by
    ext a b
    rw [Matrix.of_apply,diagonal_mul,show Z * X = _ from mul_assoc _ V X,rescale_wedge]
    unfold d
    split
    · rw [← mul_assoc, ← mul_pow,← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,
        one_pow,one_mul]
    rw [zero_mul]
  rw [he,mul_comm (G.Dvol V i),mul_assoc K]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul hd _ (norm_nonneg _) hk
  exact (vol_mul_le Z X _).trans_eq (by rw [show vol (G.q i) Z = _ from rescale_vol hg hi hV hv])
end Groups


namespace Support
theorem otherRows {n : ℕ} (G : Groups n) (V X : Mat n) (i k : ℕ)
    (hg : G.valid) (hi : i < G.last) (hk : 0 < k) (hV : G.diag V = V) (hv : V.det ≠ 0) :
    let I := G.headRows i
    let J := G.tailRows i
    let q := G.q i
    let χ := ‖rect V J J‖ * ‖(rect V I I)⁻¹‖
    let part : Compound n q := Matrix.of fun a b =>
      if (Finset.univ.filter (fun l => a l ∈ J)).card = k then wedge q (V*X) a b else 0
    ‖part‖ ≤ ‖(rect V I I).det‖ * χ^k * vol q X := by
  have _ := hk
  exact Groups.filter_vol (p := fun x => x = k) (K := (G.ratio V i)^k)
    hg hi hV hv X (pow_nonneg (G.ratio_nonneg _ _) _) (by intro l h;rw [h])

end Support
end Crossing

