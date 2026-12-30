module

public import Proofs.Stretch
public import Crossing.Concrete

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ}

theorem act_add (A B : Mat n) (v : Vec n) : act (A+B) v = act A v + act B v :=
  map_add (applyVector (ι := Fin n) v) A B

theorem act_sub (A B : Mat n) (v : Vec n) : act (A-B) v = act A v - act B v :=
  map_sub (applyVector (ι := Fin n) v) A B

theorem realMat.add {A B : Mat n} (ha : realMat A) (hb : realMat B) : realMat (A+B) :=
  fun i j => by simp [ha i j,hb i j]

theorem realMat.sub {A B : Mat n} (ha : realMat A) (hb : realMat B) : realMat (A-B) :=
  fun i j => by simp [ha i j,hb i j]

theorem realMat.smul {A : Mat n} (ha : realMat A) (x : ℝ) : realMat (x • A) :=
  fun i j => by simp [ha i j]

theorem realMat.mul {A B : Mat n} (ha : realMat A) (hb : realMat B) : realMat (A*B) := by
  rw [← conjugate_fixed, conjugate_mul,(conjugate_fixed A).mpr ha,(conjugate_fixed B).mpr hb]

theorem real_one (n : ℕ) : realMat (1 : Mat n) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem drift_real {A : Path n} (K : ℝ) {x : ℝ} (h : realMat (A x)) : realMat (drift A K x) :=
  ((real_one n).smul _).add h

namespace Sharp
open Examples Matrix Perron
variable {m : ℕ} {A B : Mat m} {d ε x : ℝ} {u : ℝ → ℝ}

def Q (m : ℕ) (t : ℝ) := (1 : Mat m) - t • closing m
def twist (m : ℕ) : Path m := fun x => Q m (x+1) * jordan m * Q m (-(x+1))

theorem closing_sq (hm : 2 ≤ m) : closing m * closing m = 0 := by
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [closing,Matrix.of_apply]
  split_ifs <;> first | omega | simp

theorem Q_mul (hm : 2 ≤ m) (t : ℝ) : Q m t * Q m (-t) = 1 := by
  simp only [Q,neg_smul,sub_neg_eq_add,sub_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,closing_sq hm,smul_zero]
  abel

theorem Q_mul' (hm : 2 ≤ m) (t : ℝ) : Q m (-t) * Q m t = 1 := by
  simpa using Q_mul hm (-t)

theorem Q_closing (hm : 2 ≤ m) (t : ℝ) : Q m t * closing m = closing m := by
  simp [Q,sub_mul,closing_sq hm]

theorem twist_eq (hm : 2 ≤ m) (K : ℝ) : polynomialPath m K = drift (twist m) K := by
  funext t
  change _ + Q m (t+1) * jordan m * (Q m (t+1))⁻¹ = _
  rw [Matrix.inv_eq_right_inv (Q_mul hm (t+1))]
  rfl

theorem twist_smooth (m : ℕ) (k : ℕ) : ContDiff ℝ k (twist m) := by
  unfold twist Q
  fun_prop

theorem twist_roots (hm : 2 ≤ m) (t : ℝ) : roots (twist m t) = roots (jordan m) := by
  unfold roots twist
  rw [charpoly_mul_comm,← mul_assoc,Q_mul' hm,one_mul]

theorem twist_top (hm : 2 ≤ m) (t : ℝ) : alpha (twist m t) 0 = 0 := by
  let _ : NeZero m := ⟨by omega⟩
  have he : loop m ((0:ℝ)^m) = jordan m := by simp [loop, zero_pow (NeZero.ne m)]
  have ht := loop_alpha (r := m) (le_refl (0:ℝ))
  rw [he] at ht
  simpa only [alpha,parts,twist_roots hm] using ht

theorem twist_trace (hm : 2 ≤ m) (t : ℝ) : (twist m t).trace = 0 := by
  unfold twist
  rw [trace_mul_cycle,Q_mul' hm,one_mul]
  simpa [loop] using loop_trace hm 0

theorem twist_flow (hm : 2 ≤ m) (hd : d^m = ε) (he : 0 < ε) (x : ℝ) :
    U (twist m) ε x (-1) = Q m (x+1) * U (slow m (fun _ => 1) (-1) d ε) ε x (-1) := by
  have hq (t : ℝ) : HasDerivAt (fun y => Q m (y+1)) (-closing m) t := by
    simpa [Q,Function.comp_def] using
      ((((hasDerivAt_id' t).add_const 1).smul_const (closing m)).const_sub (1 : Mat m))
  have hrel (t : ℝ) : ε⁻¹ • (twist m t * Q m (t+1)) =
      -closing m + ε⁻¹ • (Q m (t+1) * slow m (fun _ => 1) (-1) d ε t) := by
    simp only [twist,slow,loop,mul_assoc,Q_mul' hm,mul_one,hd,mul_add,
      mul_smul_comm,Q_closing hm,smul_add,inv_smul_smul₀ he.ne']
    abel
  have hh := U_intertwine (ε := ε) (V := fun _ => -closing m) (twist_smooth m 0).continuous
    (slow_cont m continuous_const (-1) d ε) hq hrel x (-1)
  simpa [Q] using hh


theorem Q_first (hm : 2 ≤ m) [NeZero m] (t : ℝ) (v : Vec m) :
    act (Q m t) v 0 = v 0 := by
  rw [Q,act_sub,act_one,smul_act]
  have he : act (closing m) v 0 = 0 := by
    change ∑ j, closing m 0 j * v j = 0
    simp [closing,show 1 ≠ m by omega]
  simp [he]

theorem jordan_real (m : ℕ) : realMat (jordan m) := by
  simpa [loop] using loop_real m 0

theorem closing_real (m : ℕ) : realMat (closing m) := by
  intro i j
  simp [closing]
  split <;> simp

theorem twist_real (m : ℕ) (x : ℝ) : realMat (twist m x) := by
  have h (t) : realMat (Q m t) := (real_one _).sub ((closing_real _).smul _)
  exact ((h _).mul (jordan_real _)).mul (h _)

open Polynomial

def poly (F : Path m) := ∃ P : Fin m → Fin m → Polynomial ℝ,
  ∀ x : ℝ, ∀ i j, F x i j = ((P i j).eval x : ℝ)

theorem poly.const (ha : realMat A) : poly (fun _ => A) := by
  refine ⟨fun i j => C (A i j).re,?_⟩
  intro x i j
  simp [Complex.ext_iff,ha i j]

variable {F G : Path m}

theorem poly.sub (hf : poly F) (hg : poly G) : poly (fun x => F x - G x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨fun i j => p i j - q i j,by intro x i j; simp [hp,hq]⟩

theorem poly.mul (hf : poly F) (hg : poly G) : poly (fun x => F x * G x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨fun i j => ∑ k, p i k * q k j,by
    intro x i j; simp [Matrix.mul_apply,Polynomial.eval_finsetSum,hp,hq]⟩

theorem poly.smul (hf : poly F) (p : Polynomial ℝ) :
    poly (fun x => p.eval x • F x) := by
  obtain ⟨q,hq⟩ := hf
  exact ⟨fun i j => p * q i j,by intro x i j; simp [hq]⟩

theorem fixed (hm : 2 ≤ m) (K : ℝ) :
    fixedPolynomial (fun _ => polynomialPath m K) (-1) (3/2) := by
  have hQ (p : Polynomial ℝ) : poly (fun x => Q m (p.eval x)) :=
    (poly.const (real_one _)).sub ((poly.const (closing_real _)).smul p)
  have he (x : ℝ) : (X + 1 : Polynomial ℝ).eval x = x+1 := by
    rw [Polynomial.eval_add,eval_X,eval_one]
  have hl : poly (fun x => Q m (x+1)) := by
    convert hQ (X+1) using 1
    funext x
    exact congrArg (Q m) (he x).symm
  have hr : poly (fun x => Q m (-(x+1))) := by
    convert hQ (-(X+1)) using 1
    funext x
    apply congrArg (Q m)
    rw [Polynomial.eval_neg,he]
  have h := (hl.mul (poly.const (jordan_real _))).mul hr
  have hk := ((poly.const (real_one m)).smul (-(C K*X))).sub h
  have hn := hk.smul (-1)
  have hp : poly (polynomialPath m K) := by
    rw [twist_eq hm]
    unfold drift twist
    simpa [neg_sub,add_comm] using hn
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,Eventually.of_forall fun _ x _ => hp x⟩

end Sharp
end Crossing
