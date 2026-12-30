module

public import Proofs.BorderFlow
public import Proofs.Disk

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Border
open Matrix
variable {n j m : ℕ} {A B : Mat n} {z w : ℂ} {v : Vec n}
  {F : Path n} {ε s ρ M L a b x r : ℝ}

def skip (I : Index n j) : Index (n+1) j :=
  OrderEmbedding.ofStrictMono (fun i => (I i).succ) (Fin.strictMono_succ.comp I.strictMono)

def take (I : Index n j) : Index (n+1) (j+1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i => (I i).succ))
    (Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _,Fin.strictMono_succ.comp I.strictMono⟩)

@[simp] theorem take_zero (I : Index n j) : take I 0 = 0 := rfl
@[simp] theorem take_succ (I : Index n j) (i : Fin j) : take I i.succ = (I i).succ :=
  by simp [take]

theorem skip_inj : Function.Injective (skip (n := n) (j := j)) := by
  intro I J h
  ext i : 1
  exact Fin.succ_injective _ (congrArg (fun B : Index (n+1) j => B i) h)

theorem take_inj : Function.Injective (take (n := n) (j := j)) := by
  intro I J h
  ext i : 1
  apply Fin.succ_injective
  rw [← take_succ,← take_succ,h]

theorem skip_wedge (j : ℕ) (z : ℂ) (A : Mat n) :
    (wedge j (enlarge z A)).submatrix (skip (j := j)) skip = wedge j A := by
  ext I J : 1
  simp only [wedge,submatrix_apply,Matrix.of_apply]
  rfl

theorem take_wedge (j : ℕ) (z : ℂ) (A : Mat n) :
    (wedge (j+1) (enlarge z A)).submatrix (take (j := j)) take = z • wedge j A := by
  ext I J : 1
  have hm : (enlarge z A).submatrix (take I) (take J) = enlarge z (A.submatrix I J) := by
    ext i k : 1
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp [enlarge]
  simp only [wedge,submatrix_apply,Matrix.of_apply,hm,Matrix.smul_apply,smul_eq_mul]
  exact lower_det z _ _

theorem vol_high (hj : j ≤ n) (z : ℂ) (A : Mat n) :
    ‖z‖ * vol j A ≤ vol (j+1) (enlarge z A) := by
  let _ := index_nonempty hj
  have h := norm_minor (wedge (j+1) (enlarge z A))
    (take_inj (j := j)) (take_inj (j := j))
  rwa [take_wedge,norm_smul] at h

theorem vol_low (hj : j ≤ n) (z : ℂ) (A : Mat n) :
    vol j A ≤ vol j (enlarge z A) := by
  let _ := index_nonempty hj
  have h := norm_minor (wedge j (enlarge z A))
    (skip_inj (j := j)) (skip_inj (j := j))
  rwa [skip_wedge] at h

theorem grow_high (r : ℝ) (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    (hj : j ≤ n) (he : 0 < ε) :
    (b-a)*r + growth F ε j b a ≤ growth (extend r F) ε (j+1) b a := by
  have hv := Propagation.vol_positive hab (int_of_Icc hab hf.integrableOn_Icc)
    hj (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ε
  have ht := vol_high hj (Real.exp (r*(b-a)/ε)) (U F ε b a)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_log
    (mul_pos (Real.exp_pos _) hv) ht) he.le
  rw [Real.log_mul (Real.exp_pos _).ne' hv.ne',Real.log_exp,mul_add,
    mul_div_cancel₀ _ he.ne',mul_comm r] at hb
  rw [growth,growth,extend_U r hab hf (right_mem_Icc.mpr hab)]
  simpa only [mul_comm r] using hb

theorem grow_low (r : ℝ) (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    (hj : j ≤ n) (he : 0 < ε) :
    growth F ε j b a ≤ growth (extend r F) ε j b a := by
  have hv := Propagation.vol_positive hab (int_of_Icc hab hf.integrableOn_Icc)
    hj (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ε
  rw [growth,growth,extend_U r hab hf (right_mem_Icc.mpr hab)]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hv (vol_low hj _ _)) he.le

end Border
end Crossing
