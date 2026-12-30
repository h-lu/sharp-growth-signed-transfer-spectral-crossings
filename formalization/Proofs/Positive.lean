module

public import Proofs.Perron
public import Crossing.Examples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Perron
open Matrix
variable {r : ℕ} {P : RMat r} {v w : Fin r → ℝ} {μ : ℝ}

open Volterra Examples

def entry (v : Fin r → ℝ) (i : Fin r) : Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => (matRe r X *ᵥ v) i
    map_add' := by intro A B; simp [Matrix.add_mulVec]
    map_smul' := by intro a X; simp [Matrix.smul_mulVec] }

variable {A : Path r} {x : ℝ}

theorem flow_ge (hc : Continuous A) (hr : ∀ t, realMat (A t))
    (hp : ∀ t (w : Fin r → ℝ), 0 ≤ w → 0 ≤ matRe r (A t) *ᵥ w)
    (hx : 0 ≤ x) (hv : 0 ≤ v) :
    v + matRe r (∫ t in (0:ℝ)..x, A t) *ᵥ v ≤ matRe r (U A 1 x 0) *ᵥ v := by
  have h0 (y : ℝ) := left_mem_uIcc (a := (0 : ℝ)) (b := y)
  have hi (y : ℝ) := hc.intervalIntegrable (μ := volume) 0 y
  have hn (k : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ matRe r (term A 1 0 k y) *ᵥ v := by
    induction k with
    | zero => intros; simpa [term] using hv
    | succ k ih =>
      intro y hy i
      simp only [term,inv_one,one_smul]
      change 0 ≤ entry v i _
      rw [← (entry v i).intervalIntegral_comp_comm
        ((hi y).mul_continuousOn (term_cont (hi y) (h0 y) 1 k))]
      refine intervalIntegral.integral_nonneg hy (fun t ht => ?_)
      change 0 ≤ (matRe r (A t * term A 1 0 k t) *ᵥ v) i
      rw [← cx_matRe (hr t),matRe_mul,← mulVec_mulVec]
      exact hp t _ (ih t ht.1) i
  have hs := (norm_summable (hi x) (h0 x) right_mem_uIcc 1).of_norm
  intro i
  change _ ≤ entry v i (∑' k, term A 1 0 k x)
  rw [(entry v i).map_tsum hs]
  have he : Summable (fun k => entry v i (term A 1 0 k x)) :=
    hs.map _ (entry v i).continuous
  refine le_trans ?_ (he.sum_le_tsum (Finset.range 2) (fun k _ => hn k x hx i))
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  change _ ≤ (matRe r (term A 1 0 0 x) *ᵥ v) i + (matRe r (term A 1 0 1 x) *ᵥ v) i
  simp [term]

theorem flow_incr (hc : Continuous A) (hr : ∀ t, realMat (A t))
    (hp : ∀ t (w : Fin r → ℝ), 0 ≤ w → 0 ≤ matRe r (A t) *ᵥ w)
    (hx : 0 ≤ x) (hv : 0 ≤ v) :
    v ≤ matRe r (U A 1 x 0) *ᵥ v := by
  refine le_trans (le_add_of_nonneg_right ?_) (flow_ge hc hr hp hx hv)
  intro i
  change 0 ≤ entry v i _
  rw [← (entry v i).intervalIntegral_comp_comm (hc.intervalIntegrable 0 x)]
  exact intervalIntegral.integral_nonneg hx fun t _ => hp t v hv i


def loop (r : ℕ) (a : ℝ) := jordan r + a • closing r
def gen (r : ℕ) (u : ℝ → ℝ) : Path r := fun t => loop r (u t)

theorem loop_real (r : ℕ) (a : ℝ) : realMat (loop r a) := by
  intro i j
  simp [loop,jordan,closing]
  split_ifs <;> simp

theorem loop_formula (r : ℕ) (i j : Fin r) (a : ℝ) :
    loop r a i j = if j = shift i 1 then (if i.val+1 = r then (a : ℂ) else 1) else 0 := by
  have he : (shift i 1).val = if i.val+1 = r then 0 else i.val+1 := by
    simp only [shift]
    split
    · rename_i h; rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [loop, jordan, closing, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Fin.ext_iff, he]
  split_ifs <;> first | omega | simp

theorem loop_action (a : ℝ) (y : Fin r → ℂ) (i : Fin r) :
    (loop r a *ᵥ y) i = (if i.val+1 = r then (a : ℂ) else 1) * y (shift i 1) := by
  simp [mulVec,dotProduct,loop_formula,ite_mul]

theorem loop_pos (a : ℝ) (ha : 0 ≤ a) (w : Fin r → ℝ) (hw : 0 ≤ w) :
    0 ≤ matRe r (loop r a) *ᵥ w := by
  intro i
  change 0 ≤ ∑ j, (loop r a i j).re * w j
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg _ (hw j)
  rw [loop_formula]
  split_ifs <;> simp [ha]

theorem loop_step (v : Fin r → ℝ) (i : Fin r) :
    (matRe r (loop r 1) *ᵥ v) i = v (shift i 1) := by
  change ∑ j, (loop r 1 i j).re * v j = _
  simp [loop_formula,apply_ite Complex.re,ite_mul]

variable {u : ℝ → ℝ}

theorem gen_cont (r : ℕ) (hc : Continuous u) : Continuous (gen r u) :=
  continuous_const.add (hc.smul continuous_const)

theorem gen_cycle (r : ℕ) (hc : Continuous u) (hu : ∀ t, 0 ≤ u t)
    (hi : (∫ t in (0:ℝ)..1, u t) = 1) :
    cycle (matRe r (U (gen r u) 1 1 0)) := by
  intro w hw i
  have he : (∫ t in (0:ℝ)..1, gen r u t) = loop r 1 := by
    unfold gen loop
    rw [intervalIntegral.integral_add (g := fun x => u x • closing r) intervalIntegrable_const
      ((hc.smul continuous_const).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_smul_const, hi, sub_zero,one_smul]
  have ht := flow_ge (gen_cont r hc) (fun t => loop_real r _)
    (fun t => loop_pos _ (hu t)) zero_le_one hw i
  rwa [he,Pi.add_apply,loop_step] at ht

theorem gen_real (r : ℕ) (hc : Continuous u) (hx : 0 ≤ x) :
    realMat (U (gen r u) 1 x 0) :=
  U_real hx ((gen_cont r hc).intervalIntegrable 0 x)
    left_mem_uIcc right_mem_uIcc _ fun _ _ => loop_real _ _

end Perron
end Crossing
