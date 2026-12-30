module

public import Proofs.RescaledFlow
public import Proofs.MovingRegion

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
open Volterra
variable {n : ℕ} {ι : Type} [DecidableEq ι] {J : Finset ι}
  {Q : ι → Mat n → Mat n} {i j : ι} {a b c g x t M L F K M₂ : ℝ}
  {S : Set (Mat n)} {A P B : Path n} {Y X : Mat n}


def splitting (J : Finset ι) (Q : ι → Mat n → Mat n) (Y : Mat n) : Prop :=
  (∀ i ∈ J, ContDiffAt ℝ 2 (Q i) Y) ∧ (∑ i ∈ J, Q i Y) = 1 ∧
    (∀ i ∈ J, ∀ j ∈ J, Q i Y * Q j Y = if i = j then Q i Y else 0)

def motion (A : Path n) (c b : ℝ) (x : ℝ) := (A x, diffAt A c b x)

def speed (Q : ι → Mat n → Mat n) (i : ι) (u : Mat n × Mat n) :=
  fderiv ℝ (Q i) u.1 u.2

def generator (J : Finset ι) (Q : ι → Mat n → Mat n) (u : Mat n × Mat n) :=
  ∑ i ∈ J, speed Q i u * Q i u.1

theorem generator_smooth {u : Mat n × Mat n} (h : splitting J Q u.1) :
    ContDiffAt ℝ 1 (generator J Q) u := by
  apply ContDiffAt.sum
  intro i hi
  have hf := h.1 i hi
  exact (((hf.fderiv_right (m := 1) (by norm_num)).comp u contDiffAt_fst).clm_apply
    contDiffAt_snd).mul ((hf.of_le (by norm_num)).comp u contDiffAt_fst)

theorem speed_deriv (ha : ContDiffOn ℝ 1 A (Icc c b)) (hx : x ∈ Icc c b)
    (h : splitting J Q (A x)) (hi : i ∈ J) :
    HasDerivWithinAt (Q i ∘ A) (speed Q i (motion A c b x)) (Icc c b) x :=
  ((h.1 i hi).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt _
    (ha.differentiableOn one_ne_zero x hx).hasDerivWithinAt

theorem diff_product (hcb : c < b) (ha : ContDiffOn ℝ 1 A (Icc c b))
    (hq : ∀ y ∈ Icc c b, splitting J Q (A y)) (hx : x ∈ Icc c b)
    (hi : i ∈ J) (hj : j ∈ J) :
    speed Q i (motion A c b x) * Q j (A x) + Q i (A x) * speed Q j (motion A c b x) =
    if i = j then speed Q i (motion A c b x) else 0 := by
  have he := (speed_deriv ha hx (hq x hx) hi).mul (speed_deriv ha hx (hq x hx) hj)
  have hu := uniqueDiffOn_Icc hcb x hx
  split
  next e =>
    subst j
    have hh : ∀ y ∈ Icc c b, (Q i ∘ A) y = ((Q i ∘ A) * (Q i ∘ A)) y :=
      fun y hy => by simpa using ((hq y hy).2.2 i hi i hi).symm
    exact ((he.congr hh (hh x hx)).derivWithin hu).symm.trans
      ((speed_deriv ha hx (hq x hx) hi).derivWithin hu)
  next e =>
    have hh : ∀ y ∈ Icc c b, (0 : Path n) y = ((Q i ∘ A) * (Q j ∘ A)) y :=
      fun y hy => by simpa [e] using ((hq y hy).2.2 i hi j hj).symm
    exact ((he.congr hh (hh x hx)).derivWithin hu).symm.trans (by simp)

theorem commutator (hcb : c < b) (ha : ContDiffOn ℝ 1 A (Icc c b))
    (hq : ∀ y ∈ Icc c b, splitting J Q (A y)) (hx : x ∈ Icc c b)
    (hi : i ∈ J) :
    speed Q i (motion A c b x) + Q i (A x) * generator J Q (motion A c b x) =
    generator J Q (motion A c b x) * Q i (A x) := by
  let V := speed Q i (motion A c b x)
  have h : ∀ j ∈ J, Q i (A x) * (speed Q j (motion A c b x) * Q j (A x)) =
      (if j = i then V * Q i (A x) else 0) - V * Q j (A x) := by
    intro j hj
    have hp := diff_product hcb ha hq hx hi hj
    rw [← mul_assoc, eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hp),sub_mul,mul_assoc V,
      (hq x hx).2.2 j hj j hj,ite_eq_left rfl]
    by_cases he : i = j
    · subst j; simp [V]
    simp [he, Ne.symm he,V]
  unfold generator
  change V + _ * (∑ j ∈ J, speed Q j _ * Q j (A x)) =
    (∑ j ∈ J, speed Q j _ * Q j (A x)) * _
  rw [Finset.mul_sum, Finset.sum_congr rfl h,Finset.sum_sub_distrib,← Finset.mul_sum,
    (hq x hx).2.1,mul_one,Finset.sum_ite_eq' _ i _,ite_eq_left hi,
    Finset.sum_mul,Finset.sum_eq_single_of_mem i hi, mul_assoc,
    (hq x hx).2.2 i hi i hi,ite_eq_left rfl]
  · change V + (V * _ - V) = V * _
    abel
  intro j hj he
  rw [mul_assoc,(hq x hx).2.2 j hj i hi,ite_eq_right he,mul_zero]


def driver (J : Finset ι) (Q : ι → Mat n → Mat n) (A : Path n) (c b : ℝ) : Path n :=
  generator J Q ∘ motion A c b

theorem driver_cont (hcb : c < b) (ha : ContDiffOn ℝ 1 A (Icc c b))
    (hq : ∀ y ∈ Icc c b, splitting J Q (A y)) :
    ContinuousOn (driver J Q A c b) (Icc c b) := by
  have h := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcb)).mp ha
  have hd : ContinuousOn (motion A c b) (Icc c b) :=
    ha.continuousOn.prodMk h.2
  exact fun y hy => (generator_smooth (u := motion A c b y) (hq y hy)).continuousAt.comp_continuousWithinAt
    (hd y hy)

theorem transport (hcb : c < b) (ha : ContDiffOn ℝ 1 A (Icc c b))
    (hq : ∀ y ∈ Icc c b, splitting J Q (A y)) (hx : x ∈ Icc c b)
    (hi : i ∈ J) :
    Q i (A x) * U (driver J Q A c b) 1 x c =
      U (driver J Q A c b) 1 x c * Q i (A c) := by
  let B := driver J Q A c b
  have hc := left_mem_Icc.mpr hcb.le
  have hd : ContinuousOn B (Icc c b) := driver_cont hcb ha hq
  have hp : ContDiffOn ℝ 1 (Q i ∘ A) (Icc c b) := fun y hy =>
    (((hq y hy).1 i hi).of_le (by norm_num)).comp_contDiffWithinAt y (ha y hy)
  have he : Evolves B 1 c b ((Q i ∘ A) * fun u => U B 1 u c) := by
    apply evolves_classical (hp.mul (smooth_U hcb hd hc 1)) hcb.le
    intro y hy
    have h := deriv_U hcb.le hd hc hy 1
    simp only [inv_one,one_smul] at h
    have hv := (speed_deriv ha hy (hq y hy) hi).mul h
    have hh : speed Q i (motion A c b y) + Q i (A y)*B y = B y * Q i (A y) :=
      commutator hcb ha hq hy hi
    simp only [Function.comp_apply,inv_one,one_smul] at hv ⊢
    rw [← mul_assoc,← add_mul,hh,mul_assoc] at hv
    exact hv
  simpa only [Pi.mul_apply,Function.comp_apply,U_aa, mul_one] using he.eval hd hc hx

end Spectral
end Crossing

