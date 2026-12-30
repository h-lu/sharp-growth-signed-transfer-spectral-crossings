module

public import Proofs.Fundamental
public import Proofs.Observation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section Action
variable {ι κ τ : Type} [Fintype κ] [Fintype τ]
  [DecidableEq κ] [DecidableEq τ]

@[simp] theorem act_one (v : Vect κ) : act (1 : Matrix κ κ ℂ) v = v := by
  change Matrix.toLpLin 2 2 1 v = v
  rw [Matrix.toLpLin_one]
  rfl

@[simp] theorem act_zero (A : Matrix ι κ ℂ) : act A 0 = 0 := map_zero (Matrix.toEuclideanLin A)

theorem act_mul (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) (v : Vect τ) :
    act (A * B) v = act A (act B v) := by
  change Matrix.toLpLin 2 2 (A * B) v = _
  rw [Matrix.toLpLin_mul 2 2 2]
  rfl

theorem act_real_smul (A : Matrix ι κ ℂ) (δ : ℝ) (v : Vect κ) :
    act A (δ • v) = δ • act A v := (Matrix.toEuclideanLin A).map_smul_of_tower δ v

variable [Fintype ι]

def applyVector (v : Vect κ) : Matrix ι κ ℂ →L[ℝ] Vect ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => act M v
    map_add' := by intro M N; simp [act]
    map_smul' := by
      intro c M
      change Matrix.toEuclideanLin (c • M) v = c • Matrix.toEuclideanLin M v
      exact congrArg (fun f : Vect κ →ₗ[ℂ] Vect ι => f v)
        (Matrix.toEuclideanLin.toLinearMap.map_smul_of_tower c M) }

theorem smul_act (A : Matrix ι κ ℂ) (δ : ℝ) (v : Vect κ) :
    act (δ • A) v = δ • act A v := (applyVector (ι := ι) v).map_smul δ A

end Action

variable {n : ℕ} {a b t x ε : ℝ} {A : Path n} {v : Vec n}

theorem int_of_Icc (hab : a ≤ b) (hA : IntegrableOn A (Icc a b)) :
    IntervalIntegrable A volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA

theorem act_U_ne (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hv : v ≠ 0) (ε : ℝ) :
    act (U A ε x t) v ≠ 0 := by
  intro hz
  have hinv := U_mul_reverse hab (int_of_Icc hab hA) (t := x) (x := t)
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]) ε
  apply hv
  rw [← act_one v, ← hinv, act_mul, hz, act_zero]

theorem radius_pos (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hv : v ≠ 0) (ε : ℝ) :
    0 < radius A ε t v x :=
  norm_pos_iff.mpr (act_U_ne hab hA ht hx hv ε)

theorem orbit_ac (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (ε : ℝ) (v : Vec n) :
    AbsolutelyContinuousOnInterval (fun x => act (U A ε x t) v) a b :=
  (applyVector (ι := Fin n) v).lipschitzWith.comp_absolutelyContinuousOnInterval
    (evolves_U hab (int_of_Icc hab hA) (t := t) (by rwa [uIcc_of_le hab]) ε).1

theorem orbit_deriv (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (ε : ℝ) (v : Vec n) :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt (fun y => act (U A ε y t) v)
      (ε⁻¹ • act (A x) (act (U A ε x t) v)) x := by
  have hd := (evolves_U hab (int_of_Icc hab hA) (t := t) (by rwa [uIcc_of_le hab]) ε).2
  filter_upwards [hd] with x hx
  rw [← act_mul, ← smul_act]
  exact (applyVector (ι := Fin n) v).hasFDerivAt.comp_hasDerivAt x hx


theorem level_cont (hab : a ≤ b) (hA : IntegrableOn A (Icc a b))
    (ht : t ∈ Icc a b) (hv : v ≠ 0) (ε : ℝ) :
    ContinuousOn (level A ε t v) (Icc a b) := by
  have hc := (orbit_ac hab hA ht ε v).continuousOn
  rw [uIcc_of_le hab] at hc
  exact continuousOn_const.mul (hc.norm.log fun _ hx => (radius_pos hab hA ht hx hv ε).ne')

theorem level_neg (he : 0 < ε) (hr : 0 < radius A ε t v x) :
    level A ε t v x < 0 ↔ radius A ε t v x < 1 := by
  unfold level
  rw [← Real.log_neg_iff hr]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ he (b := Real.log (radius A ε t v x)) (c := 0))

theorem level_vanish (he : 0 < ε) (hr : 0 < radius A ε t v x) :
    level A ε t v x = 0 ↔ radius A ε t v x = 1 := by
  rw [level, mul_eq_zero_iff_left he.ne']
  constructor
  · intro hz
    exact Real.log_injOn_pos hr zero_lt_one (hz.trans Real.log_one.symm)
  · intro hz
    rw [hz, Real.log_one]

theorem firstReturn_iff (hab : a ≤ b) (he : 0 < ε) (hA : IntegrableOn A (Icc a b))
    (hv : v ≠ 0) :
    firstReturn A ε a b v x ↔ firstZero a b (level A ε a v) x := by
  have hp := fun u (hu : u ∈ Icc a b) => radius_pos hab hA (left_mem_Icc.mpr hab) hu hv ε
  unfold firstReturn firstZero
  refine and_congr_right fun hx => and_congr (level_vanish he (hp _ (Ioc_subset_Icc_self hx))).symm ?_
  refine forall_congr' fun y => forall_congr' fun hy => (level_neg he (hp y ?_)).symm
  exact ⟨hy.1.le, hy.2.le.trans hx.2⟩

theorem entry.nonzero {a₀ : ℝ} (hv : entry A ε a a₀ b v) : v ≠ 0 :=
  norm_ne_zero_iff.mp (hv.2.2.1.symm ▸ one_ne_zero)

theorem entry.after {a₀ : ℝ} (hv : entry A ε a a₀ b v)
    (hx : firstReturn A ε a b v x) : a₀ < x :=
  lt_of_not_ge fun h => (hv.2.2.2 _ ⟨hx.1.1, h⟩).ne hx.2.1

end Crossing

