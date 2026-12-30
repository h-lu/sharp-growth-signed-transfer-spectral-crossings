module

public import Proofs.ExactBlocks
public import Proofs.RowSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Matrix

def traceRows (I : Rows n) (X : Mat n) : ℝ := ∑ k ∈ I, (X k k).re

theorem trace_rect (X : Mat n) (I : Rows n) : (rect X I I).trace.re = traceRows I X := by
  rw [Matrix.trace,Complex.re_sum,traceRows,← Finset.sum_coe_sort I (fun k => (X k k).re)]
  rfl

theorem trace_take (X : Mat n) (I : Rows n) : (takeMat I X).trace.re = traceRows I X := by
  rw [← trace_rect,Matrix.trace_eq_sum_roots_charpoly,Matrix.trace_eq_sum_roots_charpoly,
    charpoly_takeMat]

theorem traceRows_bound (I : Rows n) (X : Mat n) : |traceRows I X| ≤ n * ‖X‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_card_nsmul I (fun i => |(X i i).re|) ‖X‖
    (fun i _ => (Complex.abs_re_le_norm _).trans (entry_le X i i)))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)) (norm_nonneg _)

theorem continuous_traceRows (I : Rows n) : Continuous (traceRows I) := by
  apply continuous_finsetSum
  intro k _
  exact Complex.continuous_re.comp ((continuous_apply k).comp
    ((continuous_apply k).comp continuous_id))

theorem traceRows_add (I : Rows n) (X Y : Mat n) :
    traceRows I (X+Y) = traceRows I X + traceRows I Y := by
  simp [traceRows,Finset.sum_add_distrib]

theorem traceRows_smul (I : Rows n) (X : Mat n) (r : ℝ) :
    traceRows I (r • X) = r * traceRows I X := by
  simp [traceRows,Finset.mul_sum,Complex.real_smul]

theorem traceRows_diag (I : Rows n) (G : Groups n) (X : Mat n) :
    traceRows I (G.diag X) = traceRows I X := by simp [traceRows,Groups.diag]

theorem spectralFrame.head_trace (h : spectralFrame G A P c b F)
    (hi : i < G.count) (hx : x ∈ Icc c b) :
    traceRows (G.headRows i) (conjugated A P x) = sigma (G.q i) (A x) := by
  let Z := conjugated A P x
  have hpart (j : ℕ) (hj : j < G.count) : traceRows (G.part j) Z =
      (((parts (A x)).drop (G.before j).card).take (G.size j)).sum := by
    have he : parts (takeMat (G.part j) Z) =
      ((parts (A x)).drop (G.before j).card).take (G.size j) := by
      rw [parts,roots,charpoly_takeMat]
      exact (h.2 x hx).2.2.2.2.2 _ hj
    rw [← trace_take,← sigma_top,sigma, List.take_of_length_le (parts_length _).le,he]
  have he : ∀ k ≤ G.count, traceRows (G.before k) Z = sigma (G.before k).card (A x) := by
    intro k hk
    induction k with
    | zero =>
      have hem : G.before 0 = ∅ := by ext; simp
      simp [hem,traceRows,sigma]
    | succ k ih =>
      have hd : Disjoint (G.before k) (G.part k) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ => (Groups.mem_before.mp h₁).ne (Groups.mem_part.mp h₂)
      have hu : traceRows (G.before (k+1)) Z = traceRows (G.before k) Z + traceRows (G.part k) Z := by
        rw [Groups.before_succ,traceRows,Finset.sum_union hd]
        rfl
      have ht : (G.before (k+1)).card = (G.before k).card + G.size k := G.q_eq k
      rw [hu, ih (by omega), hpart k hk,ht,sigma,sigma,List.take_add,List.sum_append]
  exact he (i+1) hi

namespace Terminal
variable (T)

def remainderTrace (i : ℕ) (x : ℝ) :=
  traceRows (T.G.headRows i) (T.D x * T.K x)

def Dvol (i : ℕ) (x : ℝ) := T.G.Dvol (T.V x) i

variable {T}

theorem leading_eq (T : Terminal n) (i : ℕ) (x : ℝ) :
    T.leadingTrace i x = traceRows (T.G.headRows i) (T.D x) := trace_rect _ _

namespace data

variable (h : T.data M L g F H₀)
include h

theorem leading_cont (i : ℕ) : ContinuousOn (T.leadingTrace i) (Icc T.c T.b) := by
  simp_rw [show T.leadingTrace i = _ from funext (leading_eq T i)]
  exact (continuous_traceRows _).comp_continuousOn (h.frame.continuousD h.sep.cb)

theorem rem_cont (i : ℕ) : ContinuousOn (T.remainderTrace i) (Icc T.c T.b) :=
  (continuous_traceRows _).comp_continuousOn ((h.frame.continuousD h.sep.cb).mul h.eqs.1.continuousOn)

theorem flow_trace (hi : i < T.G.count) (hx : x ∈ Icc T.c T.b) :
    traceRows (T.G.headRows i) ((T.Λ+T.errorPath) x) =
      sigma (T.G.q i) (T.A x) + -T.ε * (T.leadingTrace i x + T.remainderTrace i x) := by
  rw [Pi.add_apply,traceRows_add,Λ,h.frame.head_trace hi hx,errorPath,traceRows_smul,
    traceRows_diag,traceRows_add,leading_eq]
  rfl

end data
end Terminal
end Crossing

